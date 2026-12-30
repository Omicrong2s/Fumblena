"""Chess hint helper.  Run:  python chess_hint.py [games.pgn]
No extra packages needed. tkinter (the window) comes with Python.
For top strength, put a Stockfish program (free, works offline) next to this file."""
import glob
import math
import shutil
import subprocess
import os
import pickle
import random
import re
import sys
import time
import tkinter as tk
from tkinter import simpledialog

W, B = 1, -1
P, N, BI, R, Q, K = 1, 2, 3, 4, 5, 6
FILES = "abcdefgh"
KNIGHT = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
DIAG = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
LINE = [(1, 0), (-1, 0), (0, 1), (0, -1)]
SECONDS = 2  # thinking time per hint: lower is faster, higher is stronger
CASTLE_LOSS = {60: 3, 63: 1, 56: 2, 4: 12, 7: 4, 0: 8}


def on(r, c):
    return 0 <= r < 8 and 0 <= c < 8


# ---------- lookup tables (worked out once, so the search never does board maths) ----------
def steps_from(sq, steps):
    r, c = divmod(sq, 8)
    return tuple((r + dr) * 8 + c + dc for dr, dc in steps if on(r + dr, c + dc))


def rays_from(sq, dirs):
    rays = []
    for dr, dc in dirs:
        r, c = divmod(sq, 8)
        ray = []
        while on(r + dr, c + dc):
            r, c = r + dr, c + dc
            ray.append(r * 8 + c)
        if ray:
            rays.append(tuple(ray))
    return tuple(rays)


KNIGHT_TO = [steps_from(sq, KNIGHT) for sq in range(64)]
KING_TO = [steps_from(sq, DIAG + LINE) for sq in range(64)]
DIAG_RAYS = [rays_from(sq, DIAG) for sq in range(64)]
LINE_RAYS = [rays_from(sq, LINE) for sq in range(64)]
QUEEN_RAYS = [DIAG_RAYS[sq] + LINE_RAYS[sq] for sq in range(64)]
# squares from which a pawn of that colour attacks sq
PAWN_FROM = {side: [steps_from(sq, [(side, -1), (side, 1)]) for sq in range(64)]
             for side in (W, B)}

VALUE = (0, 100, 320, 330, 500, 900, 0)


def tables(endgame):
    t = [[0] * 64 for _ in range(13)]
    for sq in range(64):
        row, col = divmod(sq, 8)
        dist = abs(row - 3.5) + abs(col - 3.5)
        bonus = {P: (6 - row) * (15 if endgame else 6) - dist * 3, N: 30 - dist * 12,
                 BI: 20 - dist * 6, R: (row == 1) * 20, Q: 10 - dist * 3,
                 K: 30 - dist * 10 if endgame else (row - 6) * 20 + abs(col - 3.5) * 8}
        for kind, extra in bonus.items():
            t[6 + kind][sq] = int(VALUE[kind] + extra)
            t[6 - kind][sq ^ 56] = -int(VALUE[kind] + extra)  # mirrored for black
    return t


MID, END = tables(False), tables(True)

_rng = random.Random(1)
Z = [[_rng.getrandbits(64) if p != 6 else 0 for _ in range(64)] for p in range(13)]
Z_TURN = _rng.getrandbits(64)
Z_CASTLE = [_rng.getrandbits(64) for _ in range(16)]
Z_EP = [_rng.getrandbits(64) for _ in range(64)] + [0]  # index -1 means none


class State:
    """A position. Scores, hash and king squares are updated move by move."""

    def __init__(self):
        back = [R, N, BI, Q, K, BI, N, R]
        self.board = [-p for p in back] + [-P] * 8 + [0] * 32 + [P] * 8 + back
        self.turn, self.castle, self.ep = W, 15, -1
        self.refresh()

    def refresh(self):
        """Recompute everything from board/turn/castle/ep (call after editing them)."""
        b = self.board
        self.mg = sum(MID[p + 6][sq] for sq, p in enumerate(b))
        self.eg = sum(END[p + 6][sq] for sq, p in enumerate(b))
        self.material = sum(VALUE[abs(p)] for p in b)
        self.kings = {W: b.index(K), B: b.index(-K)}
        self.hash = Z_CASTLE[self.castle] ^ Z_EP[self.ep] ^ (Z_TURN if self.turn == B else 0)
        for sq, p in enumerate(b):
            self.hash ^= Z[p + 6][sq]

    def copy(self):
        s = State.__new__(State)
        s.__dict__.update(self.__dict__)
        s.board, s.kings = self.board[:], dict(self.kings)
        return s

    def key(self):
        return (tuple(self.board), self.turn, self.castle, self.ep)

    def put(self, sq, piece):
        old = self.board[sq]
        self.board[sq] = piece
        self.mg += MID[piece + 6][sq] - MID[old + 6][sq]
        self.eg += END[piece + 6][sq] - END[old + 6][sq]
        self.material += VALUE[abs(piece)] - VALUE[abs(old)]
        self.hash ^= Z[old + 6][sq] ^ Z[piece + 6][sq]

    def push(self, m):
        """Play a move in place. Returns what pop() needs to take it back."""
        frm, to, promo = m
        b, t = self.board, self.turn
        piece, victim = b[frm], b[to]
        undo = (m, piece, victim, self.castle, self.ep, self.mg, self.eg,
                self.material, self.hash)
        ep = -1
        self.put(frm, 0)
        self.put(to, t * promo if promo else piece)
        kind = abs(piece)
        if kind == P:
            if to == self.ep:
                self.put(to + 8 * t, 0)
            elif abs(to - frm) == 16:
                ep = (to + frm) // 2
        elif kind == K:
            self.kings[t] = to
            if abs(to - frm) == 2:
                rf, rt = (frm + 3, frm + 1) if to > frm else (frm - 4, frm - 1)
                self.put(rt, b[rf])
                self.put(rf, 0)
        castle = self.castle & ~CASTLE_LOSS.get(frm, 0) & ~CASTLE_LOSS.get(to, 0)
        self.hash ^= (Z_CASTLE[self.castle] ^ Z_CASTLE[castle] ^ Z_EP[self.ep]
                      ^ Z_EP[ep] ^ Z_TURN)
        self.castle, self.ep, self.turn = castle, ep, -t
        return undo

    def pop(self, undo):
        (m, piece, victim, self.castle, self.ep, self.mg, self.eg,
         self.material, self.hash) = undo
        frm, to, _ = m
        b = self.board
        t = self.turn = -self.turn
        b[frm], b[to] = piece, victim
        kind = abs(piece)
        if kind == P and to == self.ep:
            b[to + 8 * t] = -t * P
        elif kind == K:
            self.kings[t] = frm
            if abs(to - frm) == 2:
                rf, rt = (frm + 3, frm + 1) if to > frm else (frm - 4, frm - 1)
                b[rf], b[rt] = b[rt], 0


def attacked(b, sq, by):
    pawn, knight, king = by * P, by * N, by * K
    for x in PAWN_FROM[by][sq]:
        if b[x] == pawn:
            return True
    for x in KNIGHT_TO[sq]:
        if b[x] == knight:
            return True
    for x in KING_TO[sq]:
        if b[x] == king:
            return True
    queen = by * Q
    for rays, slider in ((DIAG_RAYS[sq], by * BI), (LINE_RAYS[sq], by * R)):
        for ray in rays:
            for x in ray:
                p = b[x]
                if p:
                    if p == slider or p == queen:
                        return True
                    break
    return False


def pseudo_moves(s, captures=False):
    b, t = s.board, s.turn
    moves = []
    add = moves.append
    for sq, piece in enumerate(b):
        kind = piece * t
        if kind <= 0:
            continue
        if kind == P:
            y = sq - 8 * t
            targets = [x for x in PAWN_FROM[-t][sq] if b[x] * t < 0 or x == s.ep]
            if not b[y]:
                last = y < 8 or y > 55
                if not captures or last:
                    targets.append(y)
                    if (48 <= sq < 56 if t == W else 8 <= sq < 16) and not b[y - 8 * t]:
                        targets.append(y - 8 * t)
            for to in targets:
                if to < 8 or to > 55:
                    for promo in (Q, R, BI, N):
                        add((sq, to, promo))
                else:
                    add((sq, to, 0))
        elif kind == N or kind == K:
            for to in (KNIGHT_TO if kind == N else KING_TO)[sq]:
                v = b[to] * t
                if v < 0 or (v == 0 and not captures):
                    add((sq, to, 0))
        else:
            rays = DIAG_RAYS if kind == BI else LINE_RAYS if kind == R else QUEEN_RAYS
            for ray in rays[sq]:
                for to in ray:
                    v = b[to] * t
                    if v:
                        if v < 0:
                            add((sq, to, 0))
                        break
                    if not captures:
                        add((sq, to, 0))
    if not captures and s.castle:  # castling
        home = 60 if t == W else 4
        short, long_ = (1, 2) if t == W else (4, 8)
        if b[home] == t * K and s.castle & (short | long_) and not attacked(b, home, -t):
            if (s.castle & short and b[home + 3] == t * R and not (b[home + 1] or b[home + 2])
                    and not attacked(b, home + 1, -t)):
                add((home, home + 2, 0))
            if (s.castle & long_ and b[home - 4] == t * R
                    and not (b[home - 1] or b[home - 2] or b[home - 3])
                    and not attacked(b, home - 1, -t)):
                add((home, home - 2, 0))
    return moves


def make(s, m):
    nxt = s.copy()
    nxt.push(m)
    return nxt


def in_check(s, side):
    return attacked(s.board, s.kings[side], -side)


def is_legal(s, m):
    side = s.turn
    undo = s.push(m)
    ok = not in_check(s, side)
    s.pop(undo)
    return ok


def legal_moves(s):
    return [m for m in pseudo_moves(s) if is_legal(s, m)]


def name(sq):
    return FILES[sq % 8] + str(8 - sq // 8)


# ---------- evaluation and search ----------


def evaluate(s):
    ph = min(s.material, 6400) / 6400
    return int(s.turn * (s.mg * ph + s.eg * (1 - ph))) + 10


class TimeUp(Exception):
    pass


MATE = 100000
EXACT, LOWER, UPPER = 0, 1, 2


class Searcher:
    def __init__(self, deadline):
        self.deadline, self.nodes = deadline, 0
        self.table = {}    # positions already searched
        self.killers = {}  # quiet moves that caused a cutoff at this ply
        self.history = {}  # quiet moves that have been good anywhere
        self.seen = set()  # positions on the current line or earlier in the game

    def order(self, s, moves, first=None, ply=0):
        b = s.board
        killers, history = self.killers.get(ply, ()), self.history

        def score(m):
            if m == first:
                return 10**9
            victim = b[m[1]]
            if victim:
                return 10**8 + 10 * VALUE[abs(victim)] - VALUE[abs(b[m[0]])]
            if m[2]:
                return 10**7 + m[2]
            if m in killers:
                return 10**6
            return history.get(m, 0)
        moves.sort(key=score, reverse=True)
        return moves

    def tick(self):
        self.nodes += 1
        if not self.nodes & 1023 and time.time() > self.deadline:
            raise TimeUp

    def quiesce(self, s, alpha, beta, ply):
        """Follow captures until the position is calm."""
        self.tick()
        side = s.turn
        checked = ply < 40 and in_check(s, side)
        if checked:
            moves = pseudo_moves(s)
        else:
            stand = evaluate(s)
            if stand >= beta or ply >= 40:
                return stand
            alpha = max(alpha, stand)
            moves = pseudo_moves(s, captures=True)
        any_legal = False
        for m in self.order(s, moves):
            # skip captures that cannot possibly raise alpha
            if not checked and not m[2] and stand + VALUE[abs(s.board[m[1]])] + 200 < alpha:
                continue
            undo = s.push(m)
            if in_check(s, side):
                s.pop(undo)
                continue
            any_legal = True
            score = -self.quiesce(s, -beta, -alpha, ply + 1)
            s.pop(undo)
            if score >= beta:
                return score
            alpha = max(alpha, score)
        if checked and not any_legal:
            return -MATE + ply
        return alpha

    def search(self, s, depth, alpha, beta, ply, can_pass=True):
        if s.hash in self.seen:
            return 0  # repetition is a draw
        side = s.turn
        checked = in_check(s, side)
        if checked and ply < 30:
            depth += 1  # never stop in the middle of a check
        if depth <= 0 or ply >= 40:
            return self.quiesce(s, alpha, beta, ply)
        self.tick()

        first = None
        entry = self.table.get(s.hash)
        if entry:
            d, flag, score, first = entry
            if score > MATE - 1000:
                score -= ply
            elif score < 1000 - MATE:
                score += ply
            if d >= depth and (flag == EXACT or (flag == LOWER and score >= beta)
                               or (flag == UPPER and score <= alpha)):
                return score

        static = 0 if checked else evaluate(s)
        narrow = beta - alpha == 1 and not checked and abs(beta) < MATE - 1000
        # already far ahead near the leaves: stop here
        if narrow and depth <= 3 and static - 120 * depth >= beta:
            return static

        # "null move": if passing is still good enough, this line needs little work
        if (can_pass and not checked and depth >= 3 and beta < MATE - 1000
                and static >= beta and any(p * side in (N, BI, R, Q) for p in s.board)):
            ep, h = s.ep, s.hash
            s.turn, s.ep, s.hash = -side, -1, h ^ Z_TURN ^ Z_EP[ep]
            self.seen.add(h)
            score = -self.search(s, depth - 3 - depth // 4, -beta, -beta + 1, ply + 1, False)
            self.seen.discard(h)
            s.turn, s.ep, s.hash = side, ep, h
            if score >= beta:
                return beta

        best, best_move_here, start, tried = -MATE * 2, None, alpha, 0
        here = s.hash
        self.seen.add(here)
        for m in self.order(s, pseudo_moves(s), first, ply):
            quiet = not s.board[m[1]] and not m[2]
            undo = s.push(m)
            if in_check(s, side):
                s.pop(undo)
                continue
            tried += 1
            if (narrow and quiet and depth <= 3 and tried > 4 + 3 * depth * depth
                    and best > 1000 - MATE and not in_check(s, -side)):
                s.pop(undo)
                continue  # very late quiet move close to the leaves
            if tried == 1:
                score = -self.search(s, depth - 1, -beta, -alpha, ply + 1)
            else:
                # late quiet moves get a shallower first look
                cut = 0
                if quiet and tried > 3 and depth >= 3 and not checked:
                    cut = min(depth - 2, int(0.8 + math.log(depth) * math.log(tried) / 2.5))
                score = -self.search(s, depth - 1 - cut, -alpha - 1, -alpha, ply + 1)
                if score > alpha and (cut or score < beta):
                    score = -self.search(s, depth - 1, -beta, -alpha, ply + 1)
            s.pop(undo)
            if score > best:
                best, best_move_here = score, m
            if score > alpha:
                alpha = score
            if alpha >= beta:
                if quiet:
                    self.killers[ply] = (m,) + self.killers.get(ply, ())[:1]
                    self.history[m] = self.history.get(m, 0) + depth * depth
                break
        self.seen.discard(here)
        if not tried:
            return -MATE + ply if checked else 0

        flag = LOWER if best >= beta else UPPER if best <= start else EXACT
        stored = best
        if best > MATE - 1000:
            stored += ply
        elif best < 1000 - MATE:
            stored -= ply
        self.table[s.hash] = (depth, flag, stored, best_move_here)
        return best


BRAIN = Searcher(0)  # kept between hints so earlier thinking is reused


def best_move(s, seconds=SECONDS, played=()):
    """played = hashes of earlier positions in this game."""
    s = s.copy()  # a timeout can leave the search copy half way through a line
    start = time.time()
    engine = BRAIN
    engine.deadline, engine.killers = start + seconds, {}
    engine.seen = set(played) | {s.hash}
    if len(engine.table) > 800000:
        engine.table.clear()
    moves = engine.order(s, legal_moves(s))
    best, done = moves[0], 0
    if len(moves) == 1:
        return best, done
    try:
        for depth in range(1, 40):
            alpha = -MATE * 2
            for i, m in enumerate(moves):
                undo = s.push(m)
                if i == 0:
                    score = -engine.search(s, depth - 1, -MATE * 2, -alpha, 1)
                else:
                    score = -engine.search(s, depth - 1, -alpha - 1, -alpha, 1)
                    if score > alpha:
                        score = -engine.search(s, depth - 1, -MATE * 2, -alpha, 1)
                s.pop(undo)
                if score > alpha:
                    alpha, best = score, m
            done = depth
            moves.remove(best)
            moves.insert(0, best)
            if abs(alpha) > MATE - 1000:  # forced mate found, no need to keep looking
                break
            if time.time() - start > seconds * 0.6:  # next depth would not finish
                break
    except TimeUp:
        pass
    return best, done


# ---------- optional Stockfish (offline) ----------
def fen(s):
    rows = []
    for r in range(8):
        row, gap = "", 0
        for p in s.board[r * 8:r * 8 + 8]:
            if not p:
                gap += 1
                continue
            letter = " pnbrqk"[abs(p)]
            row += (str(gap) if gap else "") + (letter.upper() if p > 0 else letter)
            gap = 0
        rows.append(row + (str(gap) if gap else ""))
    castle = "".join(c for bit, c in zip((1, 2, 4, 8), "KQkq") if s.castle & bit) or "-"
    ep = name(s.ep) if s.ep >= 0 else "-"
    return f"{'/'.join(rows)} {'w' if s.turn == W else 'b'} {castle} {ep} 0 1"


class Stockfish:
    def __init__(self, path):
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        self.p = subprocess.Popen([path], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  text=True, bufsize=1, creationflags=flags)
        self.send("uci")
        self.wait("uciok")

    def send(self, line):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()

    def wait(self, word):
        for line in self.p.stdout:
            if line.startswith(word):
                return line.split()
        raise OSError("Stockfish stopped")

    def best(self, s, seconds=1):
        self.send("position fen " + fen(s))
        self.send(f"go movetime {int(seconds * 1000)}")
        text = self.wait("bestmove")[1]
        for m in legal_moves(s):
            promo = " pnbrq"[m[2]] if m[2] else ""
            if name(m[0]) + name(m[1]) + promo == text:
                return m
        raise OSError("Unexpected move " + text)


def find_stockfish():
    here = os.path.dirname(os.path.abspath(__file__))
    found = glob.glob(os.path.join(here, "stockfish*")) + glob.glob(os.path.join(here, "stockfish", "stockfish*"))
    for path in found + [shutil.which("stockfish")]:
        if path and os.path.isfile(path) and os.access(path, os.X_OK) and not path.endswith((".zip", ".tar")):
            try:
                return Stockfish(path)
            except OSError:
                pass
    return None


# ---------- opening book from top players' games ----------
def parse_san(s, san):
    san = san.rstrip("+#!?").replace("0", "O")
    if san in ("O-O", "O-O-O"):
        home = 60 if s.turn == W else 4
        m = (home, home + (2 if san == "O-O" else -2), 0)
        return m if m in legal_moves(s) else None
    promo = 0
    if "=" in san:
        san, letter = san.split("=")
        promo = {"N": N, "B": BI, "R": R, "Q": Q}[letter[0]]
    kind = {"N": N, "B": BI, "R": R, "Q": Q, "K": K}.get(san[0], P)
    hint = san[(kind != P):-2].replace("x", "")
    for m in pseudo_moves(s):
        if (name(m[1]) == san[-2:] and abs(s.board[m[0]]) == kind and m[2] == promo
                and all(ch in name(m[0]) for ch in hint)
                and is_legal(s, m)):
            return m
    return None


def load_book(path, max_games=5000, plies=20):
    """Read the PGN once, then reuse the saved result on later runs."""
    saved = path + ".book"
    stamp = (os.path.getsize(path), os.path.getmtime(path), max_games, plies)
    try:
        with open(saved, "rb") as f:
            old_stamp, book = pickle.load(f)
        if old_stamp == stamp:
            return book
    except (OSError, ValueError, EOFError, pickle.UnpicklingError):
        pass
    book = read_pgn(path, max_games, plies)
    try:
        with open(saved, "wb") as f:
            pickle.dump((stamp, book), f)
    except OSError:
        pass  # read-only folder: just load again next time
    return book


def read_pgn(path, max_games, plies):
    book, cache, games, result, text = {}, {}, 0, "*", []

    def add_game():
        s = State()
        moves = re.sub(r"\{[^}]*\}|\$\d+|\d+\.+", " ", " ".join(text)).split()
        for san in moves[:plies]:
            key = s.key()
            if (key, san) not in cache:
                cache[key, san] = parse_san(s, san)
            m = cache[key, san]
            if m is None:
                break
            points = {"1-0": s.turn == W, "0-1": s.turn == B}.get(result, 0.5)
            stat = book.setdefault(key, {}).setdefault(m, [0, 0.0])
            stat[0] += 1
            stat[1] += float(points)
            s = make(s, m)

    with open(path, encoding="utf-8", errors="ignore") as f:
        for line in f:
            if line.startswith("["):
                if text:
                    add_game()
                    games, text = games + 1, []
                    if games >= max_games:
                        break
                if line.startswith("[Result "):
                    result = line.split('"')[1]
            elif line.strip():
                text.append(line.strip())
    if text:
        add_game()
    return book


# ---------- window ----------
GLYPH = {P: "♟", N: "♞", BI: "♝", R: "♜", Q: "♛", K: "♚"}
SIZE = 70


class App:
    def __init__(self, root, book):
        self.root, self.book = root, book
        self.canvas = tk.Canvas(root, width=8 * SIZE, height=8 * SIZE)
        self.canvas.pack()
        self.info = tk.Label(root, font=("Arial", 14), wraplength=8 * SIZE)
        self.info.pack(pady=6)
        bar = tk.Frame(root)
        bar.pack(pady=4)
        for label, cmd in (("Hint (BNM)", self.hint), ("Undo", self.undo),
                           ("Flip", self.flip), ("New game", self.reset)):
            tk.Button(bar, text=label, command=cmd).pack(side="left", padx=4)
        self.canvas.bind("<Button-1>", self.click)
        self.flipped = False
        self.fish = find_stockfish()
        self.reset()

    def reset(self):
        self.history, self.selected, self.arrow = [State()], None, None
        self.refresh()

    def undo(self):
        if len(self.history) > 1:
            self.history.pop()
        self.selected, self.arrow = None, None
        self.refresh()

    def flip(self):
        self.flipped = not self.flipped
        self.draw()

    def xy(self, sq):
        r, c = divmod(63 - sq if self.flipped else sq, 8)
        return c * SIZE, r * SIZE

    def draw(self):
        s = self.history[-1]
        self.canvas.delete("all")
        targets = [m[1] for m in legal_moves(s) if m[0] == self.selected]
        for sq in range(64):
            x, y = self.xy(sq)
            colour = "#f0d9b5" if (sq // 8 + sq % 8) % 2 == 0 else "#b58863"
            if sq == self.selected:
                colour = "#f6f669"
            elif sq in targets:
                colour = "#9bc47a"
            self.canvas.create_rectangle(x, y, x + SIZE, y + SIZE, fill=colour, width=0)
            self.canvas.create_text(x + 10, y + SIZE - 9, text=name(sq), font=("Arial", 8))
            p = s.board[sq]
            if p:
                mid = (x + SIZE // 2, y + SIZE // 2)
                if p > 0:  # white piece with dark outline
                    for dx, dy in DIAG + LINE:
                        self.canvas.create_text(mid[0] + dx, mid[1] + dy, text=GLYPH[p],
                                                font=("Arial", 40), fill="black")
                self.canvas.create_text(*mid, text=GLYPH[abs(p)], font=("Arial", 40),
                                        fill="white" if p > 0 else "black")
        if self.arrow:
            (ax, ay), (bx, by) = self.xy(self.arrow[0]), self.xy(self.arrow[1])
            h = SIZE // 2
            self.canvas.create_line(ax + h, ay + h, bx + h, by + h, width=8,
                                    fill="#2a7de1", arrow="last", arrowshape=(20, 24, 9))

    def refresh(self):
        s = self.history[-1]
        side = "White" if s.turn == W else "Black"
        if not legal_moves(s):
            text = "Checkmate!" if in_check(s, s.turn) else "Stalemate."
        else:
            text = f"{side} to move. Click a piece, then a square."
        self.info.config(text=text)
        self.draw()

    def hint(self):
        s = self.history[-1]
        if not legal_moves(s):
            return
        self.info.config(text="Thinking...")
        self.root.update()
        known = {m: v for m, v in self.book.get(s.key(), {}).items() if v[0] >= 3}
        m = None
        if self.fish:
            try:
                m = self.fish.best(s)
                why = "Stockfish"
            except OSError:
                self.fish = None  # fall back to the built-in engine
        if m is None and known:
            # smoothed win rate, so a rare lucky move does not win
            m = max(known, key=lambda k: (known[k][1] + 5) / (known[k][0] + 10))
            count, points = known[m]
            why = f"book: {count} games, scored {100 * points / count:.0f}%"
        elif m is None:
            m, depth = best_move(s, played=[p.hash for p in self.history[:-1]])
            why = f"calculated, depth {depth}"
        self.arrow = m
        extra = f" = {GLYPH[m[2]]}" if m[2] else ""
        self.draw()
        self.info.config(text=f"BNM: {name(m[0])} → {name(m[1])}{extra}  ({why})")

    def click(self, event):
        col, row = event.x // SIZE, event.y // SIZE
        if not on(row, col):
            return
        sq = row * 8 + col
        if self.flipped:
            sq = 63 - sq
        s = self.history[-1]
        options = [m for m in legal_moves(s) if m[0] == self.selected and m[1] == sq]
        if options:
            m = options[0]
            if m[2]:
                ans = simpledialog.askstring("Promotion", "q, r, b or n?") or "q"
                wanted = {"q": Q, "r": R, "b": BI, "n": N}.get(ans.lower(), Q)
                m = next(o for o in options if o[2] == wanted)
            self.history.append(make(s, m))
            self.selected, self.arrow = None, None
            self.refresh()
        else:
            self.selected = sq if s.board[sq] * s.turn > 0 else None
            self.draw()


if __name__ == "__main__":
    book = {}
    if len(sys.argv) > 1:
        print("Loading games, this can take a few minutes...")
        book = load_book(sys.argv[1])
        print("Positions learned:", len(book))
    root = tk.Tk()
    root.title("Chess hint helper")
    App(root, book)
    root.mainloop()
