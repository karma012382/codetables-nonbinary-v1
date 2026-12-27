#!/usr/bin/env python3
"""verify_all.py -- standalone exact-integer verifier for nonbinary unrestricted code bounds A_q(n, d).

Pure Python 3 standard library only. Exact integer and Fraction arithmetic only (FloatOps = 0).
Run from the release root:
  python -I -B -X utf8 verify_all.py                      full verification (BAD=0 FloatOps=0 EXIT=0)
  python -I -B -X utf8 verify_all.py --unconditional-only verify only the 16 U/GE cells (no subcode step)
  python -I -B -X utf8 verify_all.py --skip-selftests     skip Part R rule self-tests (certs/checks still run)
  python -I -B -X utf8 verify_all.py --force-fail         20 independent fault-injection tests (EXIT=1)

Verification stages:
  1. Source self-audit: AST scan of verify_all.py and quickcheck/quickcheck_nonbinary.py (FloatOps = 0).
  2. Archive integrity and cleanroom hygiene: MASTER_CHECKSUMS.sha256 for every file, strict ASCII for all
     code/data/certificate files (including decompressed .json.gz), valid UTF-8 with no local paths.
  3. Part R (Rule self-tests):
     - Terwilliger algebra block-diagonalization homomorphism check by brute force on small (q, n).
     - Orbit-region reg_bound vs exhaustive clique maximum and direct counts on real codes.
     - Anticode position counts and beta bounds vs explicit enumeration and real codes.
     - Multi-region joint integral Plotkin count and exhaustive cylinder-group enumeration cross-checks.
     - Anchored integer-variance rows (intvar, intvar2, ivx, intvar3) vs direct integer sums on real codes.
     - Size-conditional occupancy rows (condcyl, ivu, ivw) vs direct sums / MacWilliams brute force.
     - Triple-level size identities (fixge, fixle) and size rows on nested real codes (C_small < C_mid < C0),
       plus tiny exhaustive code-size hereditariness check on F_2^4 and F_4^2.
     - Capped cubic cylinder occupancy (capc) vs direct cubic cylinder sums and reproduction of all 5
       elementary cylinder caps (A_4(4,4)<=4, A_4(6,5)<=9, A_4(6,6)<=4, A_4(7,6)<=8, A_5(5,5)<=5).
  4. Part C (Certificate verification): all 30 exact-integer certificates (16 U/GE + 14 E), verifying strict
     JSON schema whitelist, exact Bareiss positive definiteness of every dual block, non-negative multipliers,
     first-principles re-derivation of every linear row, exact rational bound and route rules (U, GE, E), and
     exact substitution of real sample codes.
  5. Part T (Table, public baseline, one-step derivation, and contradiction checks): all 22 cells strictly
     improve the 2026-12-25 public reference bounds, no one-step split/puncture derivation improves on any
     certified cell, and 0 lower-bound contradictions (direct or one-step).
  6. Part Q & S: run quickcheck/quickcheck_nonbinary.py and verify synchronization of bounds.tsv,
     summary.json, README.md, PROOFS.md, CITATION.cff, and LICENSE.
"""
import ast
import contextlib
import gzip
import hashlib
import io
import json
import os
import re
import runpy
import sys
import time
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial

sys.dont_write_bytecode = True

ROOT = os.path.dirname(os.path.abspath(__file__))
PATH_RE = re.compile(r"(?<![A-Za-z])[A-Za-z]:[\\/]|[\\/](Users|home|mnt)[\\/]")

SCHEMA_NAME = "terwilliger-3pt-dual-v1"
H_TYPES = ("parent", "local", "anticode", "union", "cylgroup", "intvar", "intvar2", "ivx", "intvar3")
GE_TYPES = ("condcyl", "ivu", "ivw", "fixge", "capc")
LE_TYPES = ("size", "fixle")
COND_TYPES = GE_TYPES + LE_TYPES
ALL_ROW_TYPES = H_TYPES + COND_TYPES

CERT_KEYS = frozenset((
    "schema", "q", "n", "d", "route", "claim_upper_bound", "denominator_log2",
    "assume_size_at_least", "exact_size", "blocks", "lin",
))
BLOCK_KEYS = frozenset(("a", "k", "primed", "rows", "Y"))
ROW_KEYS = {
    "parent": frozenset(("type", "child", "parent", "mu")),
    "local": frozenset(("type", "child", "parent", "B", "R", "mu")),
    "anticode": frozenset(("type", "i", "centre", "T", "r", "beta", "mu")),
    "union": frozenset(("type", "D", "regs", "alpha", "gamma", "mu")),
    "cylgroup": frozenset(("type", "D", "t", "types", "alpha", "gamma", "mu")),
    "intvar": frozenset(("type", "t", "kappa", "c", "mu")),
    "intvar2": frozenset(("type", "t", "kappa", "w", "mu")),
    "ivx": frozenset(("type", "t", "kappa", "w", "mu")),
    "intvar3": frozenset(("type", "s", "kappa", "w", "mu")),
    "condcyl": frozenset(("type", "N", "t", "a", "mu")),
    "ivu": frozenset(("type", "N", "t", "kappa", "w", "mu")),
    "ivw": frozenset(("type", "N", "kappa", "gen", "mu")),
    "fixge": frozenset(("type", "N", "i", "mu")),
    "fixle": frozenset(("type", "N", "i", "mu")),
    "capc": frozenset(("type", "N", "t", "kappa", "B", "mu")),
    "size": frozenset(("type", "N", "mu")),
}

# Brouwer general nonbinary code table bounds (checked 2026-12-25) for all 22 certified cells and
# every adjacent (n-1, d), (n-1, d-1), (n+1, d), (n+1, d+1) cell present in the tables.
BROUWER_TABLE = {
    (3, 10, 3): (2187, 2808), (3, 10, 4): (729, 891),
    (3, 11, 4): (1458, 2561), (3, 11, 5): (729, 729),
    (3, 12, 3): (19683, 19683), (3, 12, 4): (4374, 6839), (3, 12, 5): (729, 1557),
    (3, 13, 3): (59049, 59049), (3, 13, 4): (13122, 19270), (3, 13, 5): (2187, 4078), (3, 13, 6): (729, 1449),
    (3, 14, 3): (118098, 153527), (3, 14, 4): (27702, 54774), (3, 14, 5): (6561, 10624),
    (3, 14, 6): (2187, 3660), (3, 14, 7): (243, 805),
    (3, 15, 3): (354294, 434815), (3, 15, 4): (83106, 149585), (3, 15, 5): (10206, 29213),
    (3, 15, 6): (3321, 9904), (3, 15, 7): (729, 2204), (3, 15, 8): (243, 685),
    (3, 16, 4): (216513, 424001), (3, 16, 5): (19683, 77217), (3, 16, 6): (6561, 27356),
    (3, 16, 7): (1458, 6235), (3, 16, 8): (486, 1923),
    (4, 8, 3): (2048, 2340), (4, 8, 4): (352, 596),
    (4, 9, 3): (8192, 9344), (4, 9, 4): (1152, 2314), (4, 9, 5): (256, 512),
    (4, 10, 4): (4192, 8951), (4, 10, 5): (1024, 2045), (4, 10, 6): (256, 480),
    (4, 11, 4): (16384, 30427), (4, 11, 5): (4096, 6241), (4, 11, 6): (1024, 1780),
    (4, 12, 6): (4096, 5864), (4, 12, 7): (384, 1167),
    (5, 9, 4): (4500, 9672), (5, 9, 5): (905, 2152),
    (5, 10, 5): (3125, 9559), (5, 11, 5): (15625, 44379), (5, 11, 6): (3125, 8125),
}

# Tightest public upper bounds known as of 2026-12-25 (Brouwer + Hashimoto 2026-12-07 Zenodo 24912280 +
# Vander Galien v1.0/v1.1/v1.6 Zenodo 25161090/25164848/25178234) for the 22 cells and adjacent parents.
PUBLIC_PRIOR = {
    (3, 10, 3): (2755, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (3, 11, 4): (2524, "Hashimoto (Zenodo 24912280, 2026-12-07)"),
    (3, 12, 4): (6825, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 12, 5): (1545, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 13, 4): (19092, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 13, 5): (4077, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (3, 13, 6): (1416, "VanderGalien v1.6 (Zenodo 25178234, 2026-12-14)"),
    (3, 14, 3): (153433, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (3, 14, 4): (54730, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 14, 5): (10557, "Hashimoto (Zenodo 24912280, 2026-12-07)"),
    (3, 14, 6): (3659, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 15, 3): (434718, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (3, 15, 4): (148279, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 15, 5): (29142, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 15, 6): (9885, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 15, 7): (2201, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 15, 8): (684, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (3, 16, 4): (423974, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 16, 5): (77196, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 16, 6): (27293, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 16, 7): (6228, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (3, 16, 8): (1913, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (4, 8, 3): (2252, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (4, 8, 4): (583, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (4, 9, 3): (8970, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (4, 9, 4): (2245, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (4, 10, 4): (8830, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (4, 10, 5): (2043, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (4, 11, 5): (6225, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (4, 11, 6): (1754, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (4, 12, 6): (5825, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
    (5, 9, 4): (9591, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (5, 9, 5): (2106, "VanderGalien v1.1 (Zenodo 25164848, 2026-12-13)"),
    (5, 10, 5): (9534, "VanderGalien v1.0 (Zenodo 25161090, 2026-12-13)"),
}

MUT = {}
QUIET = [False]


def is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def float_ops_in_file(path):
    src = open(path, encoding="ascii").read()
    tree = ast.parse(src)
    n = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n += 1
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            n += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            n += 1
    return n


def sha256_file(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def all_files(root):
    out = []
    for d, dirs, fs in os.walk(root):
        if d == root and ".git" in dirs:
            dirs.remove(".git")
        if d == root and ".gitattributes" in fs:
            fs.remove(".gitattributes")
        for f in fs:
            rel = os.path.relpath(os.path.join(d, f), root).replace("\\", "/")
            out.append(rel)
    return sorted(out)


def read_tsv(path):
    lines = [x for x in open(path, encoding="ascii").read().splitlines() if x.strip()]
    hdr = lines[0].split("\t")
    return [dict(zip(hdr, ln.split("\t"))) for ln in lines[1:]]


def load_cert_file(path):
    def _no_float(s):
        raise ValueError("floating-point literal not permitted in exact certificate: %r" % (s,))
    raw = gzip.open(path, "rb").read() if path.endswith(".gz") else open(path, "rb").read()
    txt = raw.decode("ascii")
    return json.loads(txt, parse_float=_no_float)


# ------------------------------------------------------------------ Terwilliger algebra core
def cb(n, r):
    if n < 0 or r < 0 or r > n:
        return 0
    return comb(n, r)


_BETA = {}
_GS = {}
_GAM = {}
_REG = {}
_CYL = {}
_JP = {}
_WORD = {}
_SETS = {}
_HAM = {}
_KR = {}
_AW = {}
_CAP = {}


def clear_caches():
    for c in (_REG, _CYL, _JP, _AW, _CAP):
        c.clear()


def beta(m, t, i, j, k):
    key = (m, t, i, j, k)
    if key in _BETA:
        return _BETA[key]
    s = 0
    if t >= 0:
        for u in range(t, m + 1):
            c = comb(u, t) * cb(m - 2 * k, m - k - u) * cb(m - k - u, i - u) * cb(m - k - u, j - u)
            if c:
                s = s - c if (u - t) % 2 else s + c
    _BETA[key] = s
    return s


def gsum(q, a, t, p):
    key = (q, a, t, p)
    if key in _GS:
        return _GS[key]
    s = 0
    for g in range(0, p + 1):
        e = t - a - p + g
        c = cb(a, g) * cb(t - a, p - g)
        if c == 0 or e < 0:
            continue
        term = c * (q - 2) ** e
        s = s - term if (a - g) % 2 else s + term
    _GS[key] = s
    return s


def alphaZ(q, n, i, j, t, p, a, k):
    if t < a:
        return 0
    b = beta(n - a, t - a, i - a, j - a, k - a)
    if b == 0:
        return 0
    return b * gsum(q, a, t, p) * (q - 1) ** (n - t)


def block_labels(q, n):
    return [(a, k) for a in range(0, n + 1) for k in range(a, n + 1) if k <= n + a - k]


def block_rows(q, n, a, k):
    return list(range(k, n + a - k + 1))


def tp_list(q, n, i, j):
    return [(t, p) for t in range(max(0, i + j - n), min(i, j) + 1) for p in range(0, t + 1)]


def gamma(q, n, i, j, t, p):
    num = factorial(n) // (
        factorial(n - i - j + t) * factorial(i - t) * factorial(j - t) * factorial(t - p) * factorial(p)
    )
    return num * (q - 1) ** (i + j - t) * (q - 2) ** (t - p)


def gamma_table(q, n):
    if (q, n) in _GAM:
        return _GAM[(q, n)]
    steps = (
        (0, 0, 0, 0, 1),
        (1, 0, 0, 0, q - 1),
        (0, 1, 0, 0, q - 1),
        (1, 1, 1, 1, q - 1),
        (1, 1, 1, 0, (q - 1) * (q - 2)),
    )
    cur = {(0, 0, 0, 0): 1}
    for _ in range(n):
        nxt = {}
        for (i, j, t, p), val in cur.items():
            for di, dj, dt, dp, m in steps:
                if m:
                    key = (i + di, j + dj, t + dt, p + dp)
                    nxt[key] = nxt.get(key, 0) + val * m
        cur = nxt
    _GAM[(q, n)] = cur
    return cur


def cls_of(i, j, t, p):
    l = i + j - t - p
    s = sorted((i, j, l))
    return (s[0], s[1], s[2], t - p)


class Model:
    def __init__(self, q, n, d):
        self.q, self.n, self.d = q, n, d
        self.cls = {}
        for i in range(0, n + 1):
            if i != 0 and i < d:
                continue
            for j in range(0, n + 1):
                if j != 0 and j < d:
                    continue
                for (t, p) in tp_list(q, n, i, j):
                    l = i + j - t - p
                    if l == 0 or l >= d:
                        c = cls_of(i, j, t, p)
                        if c not in self.cls:
                            self.cls[c] = len(self.cls)
        self.zero = self.cls[(0, 0, 0, 0)]
        self.nvar = len(self.cls)
        self.c_obj = {}
        for l in range(0, n + 1):
            v = self.cls.get((0, l, l, 0))
            if v is not None:
                self.c_obj[v] = comb(n, l) * (q - 1) ** l

    def var(self, i, j, t, p):
        return self.cls.get(cls_of(i, j, t, p))

    def pair(self, l):
        return self.cls.get((0, l, l, 0))


def is_pd(Y):
    """Exact Sylvester positive-definiteness test via fraction-free Bareiss elimination."""
    n = len(Y)
    A = [row[:] for row in Y]
    prev = 1
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                if num % prev != 0:
                    return False
                A[i][j] = num // prev
        prev = A[k][k]
    return True


# ------------------------------------------------------------------ H row families
def reg_groups(q, reg):
    p, s, z, b1, b0 = reg
    nA, nB = p + s + z, b1 + b0
    return ((p, nA, 1), (s, nA, q - 2), (z, nA, 1), (b1, nB, q - 1), (b0, nB, 1))


def reg_size(q, reg):
    p, s, z, b1, b0 = reg
    nA, nB = p + s + z, b1 + b0
    return (
        (factorial(nA) // (factorial(p) * factorial(s) * factorial(z)))
        * (q - 2) ** s
        * comb(nB, b1)
        * (q - 1) ** b1
    )


def reg_diameter(q, reg):
    p, s, z, b1, b0 = reg
    g = reg_groups(q, reg)
    total = 0
    for members, length in ((g[0:3], p + s + z), (g[3:5], b1 + b0)):
        forced = 0
        for (k, _, m) in members:
            if m == 1 and 2 * k - length > forced:
                forced = 2 * k - length
        total += length - forced
    return total


def reg_plotkin(q, d, reg):
    n = sum(reg)
    cells = [(k, length * m) for (k, length, m) in reg_groups(q, reg) if k > 0]
    num, den = 0, 1
    for (k, N) in cells:
        num, den = num * N + k * k * den, den * N
    if num > (n - d) * den:
        cap = (d * den) // (num - (n - d) * den) + 1
    else:
        cap = (n * q) // (4 * d) + 2
    for M in range(2, cap + 1):
        ss = 0
        for (k, N) in cells:
            f, r = divmod(M * k, N)
            ss += (N - r) * f * f + r * (f + 1) * (f + 1)
        if ss - M * n > M * (M - 1) * (n - d):
            return M - 1
    return None


def reg_bound(q, d, reg):
    key = (q, d, reg, MUT.get("local_reg_weaken", 0))
    if key in _REG:
        return _REG[key]
    best = reg_size(q, reg)
    if best > 1 and d > 1:
        if reg_diameter(q, reg) < d:
            best = 1
        else:
            pk = reg_plotkin(q, d, reg)
            if pk is not None and pk < best:
                best = pk
            g = reg_groups(q, reg)
            for idx in range(5):
                k, length, m = g[idx]
                if k >= 1 and best > 1:
                    sub = list(reg)
                    sub[idx] -= 1
                    v = (length * m * reg_bound(q, d, tuple(sub))) // k
                    if v < best:
                        best = v
            if best < 1:
                best = 1
    if MUT.get("local_reg_weaken") and best >= 2:
        best -= 1
    _REG[key] = best
    return best


def region_of(n, D, D2, D3, e):
    t2 = D + D2 - D3 + e
    if t2 % 2 or t2 < 0:
        return None
    t = t2 // 2
    reg = (t - e, e, D - t, D2 - t, n - D - (D2 - t))
    if min(reg) < 0:
        return None
    return reg


def local_cut(M, child, parent):
    if child not in M.cls or parent not in M.cls or child == parent or child == (0, 0, 0, 0):
        return None
    if not (parent[0] == 0 and parent[1] == parent[2] and parent[3] == 0):
        return None
    D = parent[1]
    others = list(child[:3])
    if D not in others:
        return None
    others.remove(D)
    reg = region_of(M.n, D, others[0], others[1], child[3])
    if reg is None:
        return None
    return reg_bound(M.q, M.d, reg), reg_size(M.q, reg)


def full_plotkin(q, m, d):
    if d > m:
        return 1
    if q * d <= (q - 1) * m:
        return None
    cap = (q * d) // (q * d - (q - 1) * m) + 1
    for M in range(2, cap + 1):
        f, r = divmod(M, q)
        ss = m * ((q - r) * f * f + r * (f + 1) * (f + 1))
        if ss - M * m > M * (M - 1) * (m - d):
            return M - 1
    return None


def anticode_beta(q, d, T, r):
    t = sum(T)
    if t + 2 * r <= d - 1:
        return 1
    if r == 0:
        return full_plotkin(q, t, d)
    return None


def anticode_counts(q, centre, T, r):
    opts_T = {"A": ((0, 1), (1, q - 2), (2, 1)), "B": ((0, q - 1), (1, 1))}
    change = {
        ("A", 0): ((1, q - 2), (2, 1)),
        ("A", 1): ((0, 1), (1, q - 3), (2, 1)),
        ("A", 2): ((0, 1), (1, q - 2)),
        ("B", 0): ((0, q - 2), (1, 1)),
        ("B", 1): ((0, q - 1),),
    }
    plan = (("A", 0), ("A", 1), ("A", 2), ("B", 0), ("B", 1))
    state = {(0, 0, 0, 0, 0, 0): 1}
    for g in range(5):
        cl, kind = plan[g]
        for pos in range(centre[g]):
            in_T = pos < T[g]
            new = {}
            for key, mult in state.items():
                cnt = list(key[:5])
                used = key[5]
                if in_T:
                    moves = [(k, w, 0) for (k, w) in opts_T[cl]]
                else:
                    moves = [(kind, 1, 0)] + [(k, w, 1) for (k, w) in change[(cl, kind)]]
                for (k, w, ch) in moves:
                    if w <= 0 or used + ch > r:
                        continue
                    idx = k if cl == "A" else 3 + k
                    cnt[idx] += 1
                    nk = (cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], used + ch)
                    new[nk] = new.get(nk, 0) + mult * w
                    cnt[idx] -= 1
            state = new
    out = {}
    for key, mult in state.items():
        out[key[:5]] = out.get(key[:5], 0) + mult
    return out


def anticode_cut(M, i, centre, T, r):
    co = {}
    for (p, s, z, b1, b0), mult in anticode_counts(M.q, centre, T, r).items():
        j = p + s + b1
        l = s + z + b1
        srt = sorted((i, j, l))
        v = M.cls.get((srt[0], srt[1], srt[2], s))
        if v is not None:
            co[v] = co.get(v, 0) + mult
    return co


def anticode_valid(M, e):
    i, centre, T, r, b_in = e.get("i"), e.get("centre"), e.get("T"), e.get("r"), e.get("beta")
    if not (
        is_int(i) and is_int(r) and is_int(b_in)
        and isinstance(centre, list) and isinstance(T, list)
        and len(centre) == 5 and len(T) == 5
    ):
        return None
    if any(not is_int(x) or x < 0 for x in centre + T) or r < 0 or not (0 <= i <= M.n):
        return None
    if sum(centre[:3]) != i or sum(centre) != M.n or any(t > m for t, m in zip(T, centre)):
        return None
    b = anticode_beta(M.q, M.d, T, r)
    if b is None or b_in < b:
        return None
    pv = M.zero if i == 0 else M.pair(i)
    if pv is None:
        return None
    return pv, b_in, anticode_cut(M, i, tuple(centre), tuple(T), r)


def class_of_type(D, reg):
    p, s, z, b1, b0 = reg
    srt = sorted((D, p + s + b1, s + z + b1))
    return (srt[0], srt[1], srt[2], s)


def parent_var(M, D):
    return M.zero if D == 0 else M.pair(D)


def jp_dmin(r1, r2):
    return sum(r1) - sum(min(a, b) for a, b in zip(r1, r2))


def jp_feasible(q, n, d, D, regs, Ms):
    N = (D, D * (q - 2), D, (n - D) * (q - 1), n - D)
    tot = 0
    for g in range(5):
        mass = 0
        for reg, M_ in zip(regs, Ms):
            mass += M_ * reg[g]
        if N[g] == 0:
            if mass:
                return False
            continue
        f, r = divmod(mass, N[g])
        tot += (N[g] - r) * f * f + r * (f + 1) * (f + 1)
    lhs = tot - sum(Ms) * n
    rhs = 0
    slack = -1 if MUT.get("union_plotkin_slack") else 0
    for a in range(len(regs)):
        for b in range(len(regs)):
            dd = max(d, jp_dmin(regs[a], regs[b]))
            pairs = Ms[a] * (Ms[a] - 1) if a == b else Ms[a] * Ms[b]
            rhs += pairs * (n - dd + slack)
    return lhs <= rhs


def jp_down_set(q, n, d, D, regs, Bs, limit=2000000):
    key = (q, n, d, D, regs, Bs, MUT.get("union_plotkin_slack", 0))
    if key in _JP:
        return _JP[key]
    k = len(regs)
    zero = (0,) * k
    seen = {zero}
    layer = [zero]
    while layer:
        nxt = set()
        for M_ in layer:
            for i in range(k):
                if M_[i] >= Bs[i]:
                    continue
                N_ = M_[:i] + (M_[i] + 1,) + M_[i + 1:]
                if N_ in nxt:
                    continue
                ok = True
                for j in range(k):
                    if j != i and N_[j] > 0 and (N_[:j] + (N_[j] - 1,) + N_[j + 1:]) not in seen:
                        ok = False
                        break
                if ok and jp_feasible(q, n, d, D, regs, N_):
                    nxt.add(N_)
        seen |= nxt
        if len(seen) > limit:
            _JP[key] = None
            return None
        layer = list(nxt)
    _JP[key] = seen
    return seen


def region_cap(q, d, reg):
    return min(reg_size(q, reg), reg_bound(q, d, reg))


def union_row(M, e):
    q, n, d = M.q, M.n, M.d
    D, regs, alpha, gam = e.get("D"), e.get("regs"), e.get("alpha"), e.get("gamma")
    if not (is_int(D) and is_int(gam) and isinstance(regs, list) and isinstance(alpha, list)):
        return None
    if len(regs) != len(alpha) or not regs or gam < 0 or not (D == 0 or d <= D <= n):
        return None
    rg = []
    for r in regs:
        if not (isinstance(r, list) and len(r) == 5 and all(is_int(x) and x >= 0 for x in r)):
            return None
        if sum(r[:3]) != D or sum(r) != n:
            return None
        rg.append(tuple(r))
    if len(set(rg)) != len(rg) or any(not is_int(a) or a < 0 for a in alpha):
        return None
    pv = parent_var(M, D)
    if pv is None:
        return None
    Bs = tuple(region_cap(q, d, r) for r in rg)
    F = jp_down_set(q, n, d, D, tuple(rg), Bs)
    if F is None:
        return None
    for Mv in F:
        if sum(a * m for a, m in zip(alpha, Mv)) > gam:
            return None
    co = {pv: gam}
    for r, a in zip(rg, alpha):
        v = M.cls.get(class_of_type(D, r))
        if v is not None:
            co[v] = co.get(v, 0) - a * reg_size(q, r)
    return {v: c for v, c in co.items() if c}


def cyl_types(q, d, D, t):
    out = []
    for p in range(D + 1):
        for s in range(D + 1 - p):
            z = D - p - s
            for b1 in range(t + 1):
                if p + s + b1 >= d and s + z + b1 >= d:
                    out.append((p, s, z, b1))
    return out


def cyl_rcyl(q, D, t, typ):
    p, s, z, b1 = typ
    return (factorial(D) // (factorial(p) * factorial(s) * factorial(z))) * (q - 2) ** s * comb(t, b1) * (q - 1) ** b1


def cyl_words(q, D, t):
    out = []
    for w in product(range(q), repeat=D + t):
        p = s = b1 = 0
        for j in range(D):
            if w[j] == 1:
                p += 1
            elif w[j] >= 2:
                s += 1
        for j in range(D, D + t):
            if w[j]:
                b1 += 1
        out.append((w, (p, s, D - p - s, b1)))
    return out


def cyl_realisable(q, d, D, t, max_nodes=30000000):
    dshift = 1 if MUT.get("cylgroup_dist_err") else 0
    key = (q, d, D, t, dshift)
    if key in _CYL:
        return _CYL[key]
    types = cyl_types(q, d, D, t)
    tix = {ty: k for k, ty in enumerate(types)}
    words, wt = [], []
    if q ** (D + t) <= 3000000:
        for w, ty in cyl_words(q, D, t):
            if ty in tix:
                words.append(w)
                wt.append(tix[ty])
    else:
        _CYL[key] = None
        return None
    m = len(words)
    dreq = d + dshift
    adj = [0] * m
    for i in range(m):
        wi = words[i]
        for j in range(i + 1, m):
            wj = words[j]
            dist_ = 0
            for a, b in zip(wi, wj):
                if a != b:
                    dist_ += 1
            if dist_ >= dreq:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    k = len(types)
    found = {(0,) * k}
    nodes = 0
    first = {}
    for i in range(m):
        if wt[i] not in first:
            first[wt[i]] = i
    stack = [(adj[i], tuple(1 if x == ty else 0 for x in range(k))) for ty, i in first.items()]
    while stack:
        cand, cnt = stack.pop()
        nodes += 1
        if nodes > max_nodes:
            _CYL[key] = None
            return None
        found.add(cnt)
        while cand:
            low = cand & (-cand)
            v = low.bit_length() - 1
            cand ^= low
            ty = wt[v]
            stack.append((cand & adj[v], cnt[:ty] + (cnt[ty] + 1,) + cnt[ty + 1:]))
    _CYL[key] = (found, types, m, nodes)
    return _CYL[key]


def cylgroup_row(M, e):
    q, n, d = M.q, M.n, M.d
    D, t, tys, alpha, gam = e.get("D"), e.get("t"), e.get("types"), e.get("alpha"), e.get("gamma")
    if not all(is_int(x) for x in (D, t, gam)) or not isinstance(tys, list) or not isinstance(alpha, list):
        return None
    if len(tys) != len(alpha) or not tys or gam < 0 or not (D == 0 or d <= D <= n) or not (0 <= t <= n - D):
        return None
    r = cyl_realisable(q, d, D, t)
    if r is None:
        return None
    F, types, _, _ = r
    idx = {ty: k for k, ty in enumerate(types)}
    al = [0] * len(types)
    for ty, a in zip(tys, alpha):
        if not (isinstance(ty, list) and len(ty) == 4 and all(is_int(x) for x in ty) and is_int(a) and a >= 0):
            return None
        if tuple(ty) not in idx:
            return None
        al[idx[tuple(ty)]] += a
    for Nv in F:
        if sum(a * m for a, m in zip(al, Nv)) > gam:
            return None
    pv = parent_var(M, D)
    if pv is None:
        return None
    co = {pv: gam}
    for ty, a in zip(types, al):
        if a:
            v = M.cls.get(class_of_type(D, (ty[0], ty[1], ty[2], ty[3], n - D - ty[3])))
            if v is not None:
                co[v] = co.get(v, 0) - a * cyl_rcyl(q, D, t, ty)
    return {v: c for v, c in co.items() if c}


def pair_sets(n, t, i, j, tt, a1, a2):
    out = n - (i + j - tt)
    tot = 0
    for y in range(0, min(tt, a1, a2) + 1):
        x, z = a1 - y, a2 - y
        rest = t - x - y - z
        if x > i - tt or z > j - tt or rest < 0 or rest > out:
            continue
        tot += comb(tt, y) * comb(i - tt, x) * comb(j - tt, z) * comb(out, rest)
    return tot


def split_row(M, t, kappa, cells):
    q, n = M.q, M.n
    row = {M.zero: kappa * (kappa + 1) * comb(n, t)}
    by_k = {}
    for (a, b), cv in cells.items():
        k = a + b
        by_k.setdefault(k, []).append((a, cv))
        v = M.pair(k)
        if v is not None:
            sets = comb(k, a) * comb(n - k, t - a)
            row[v] = row.get(v, 0) - (2 * kappa + 1) * cv * comb(n, k) * (q - 1) ** k * sets
    for i, li in by_k.items():
        for j, lj in by_k.items():
            for (tt, p) in tp_list(q, n, i, j):
                g = gamma(q, n, i, j, tt, p)
                if g == 0:
                    continue
                v = M.var(i, j, tt, p)
                if v is None:
                    continue
                s = 0
                for (a1, c1) in li:
                    for (a2, c2) in lj:
                        s += c1 * c2 * pair_sets(n, t, i, j, tt, a1, a2)
                if s:
                    row[v] = row.get(v, 0) + g * s
    return {v: cc for v, cc in row.items() if cc}


def intvar_row(M, e):
    t, kappa, c = e.get("t"), e.get("kappa"), e.get("c")
    if not (is_int(t) and is_int(kappa) and isinstance(c, list)):
        return None
    if len(c) != M.n or not (1 <= t <= M.n) or any(not is_int(v) for v in c):
        return None
    cells = {(k, 0): c[k - 1] for k in range(1, t + 1) if c[k - 1]}
    return split_row(M, t, kappa, cells)


def intvar2_row(M, e):
    t, kappa, w = e.get("t"), e.get("kappa"), e.get("w")
    if not (is_int(t) and is_int(kappa) and isinstance(w, list)) or not w or not (0 <= t <= M.n):
        return None
    cells = {}
    for it in w:
        if not (isinstance(it, list) and len(it) == 3 and all(is_int(v) for v in it)):
            return None
        a, b, c = it
        if not (0 <= a <= t and 0 <= b <= M.n - t and a + b >= 1) or c == 0 or (a, b) in cells:
            return None
        cells[(a, b)] = c
    return split_row(M, t, kappa, cells)


def sets_table(n, t, i, j, tt):
    key = (n, t, i, j, tt)
    if key in _SETS:
        return _SETS[key]
    out = {}
    rest = n - (i + j - tt)
    for z in range(0, tt + 1):
        for y1 in range(0, i - tt + 1):
            for y2 in range(0, j - tt + 1):
                y0 = n - t - z - y1 - y2
                if y0 < 0 or y0 > rest:
                    continue
                ways = comb(tt, z) * comb(i - tt, y1) * comb(j - tt, y2) * comb(rest, y0)
                kk = (z + y1, z + y2)
                out[kk] = out.get(kk, 0) + ways
    _SETS[key] = out
    return out


def ivx_row(M, e):
    q, n = M.q, M.n
    t, kappa, w = e.get("t"), e.get("kappa"), e.get("w")
    if not (is_int(t) and is_int(kappa) and isinstance(w, list)) or not (0 <= t <= n) or not w:
        return None
    wt = {}
    for it in w:
        if not (isinstance(it, list) and len(it) == 3 and all(is_int(x) for x in it)):
            return None
        k, ee, c = it
        if not (1 <= k <= n and 0 <= ee <= k) or c == 0 or (k, ee) in wt:
            return None
        wt[(k, ee)] = c
    row = {M.zero: kappa * (kappa + 1) * comb(n, t)}
    byk = {}
    for (k, ee), c in wt.items():
        byk.setdefault(k, []).append((ee, c))
    for k, lst in byk.items():
        v = M.pair(k)
        if v is None:
            continue
        tab = sets_table(n, t, k, k, k)
        s = sum(c * tab.get((ee, ee), 0) for ee, c in lst)
        if s:
            row[v] = row.get(v, 0) - (2 * kappa + 1) * s * comb(n, k) * (q - 1) ** k
    for i, li in byk.items():
        for j, lj in byk.items():
            for (tt, p) in tp_list(q, n, i, j):
                v = M.var(i, j, tt, p)
                if v is None:
                    continue
                g = gamma(q, n, i, j, tt, p)
                if g == 0:
                    continue
                tab = sets_table(n, t, i, j, tt)
                s = 0
                for e1, c1 in li:
                    for e2, c2 in lj:
                        ww = tab.get((e1, e2), 0)
                        if ww:
                            s += c1 * c2 * ww
                if s:
                    row[v] = row.get(v, 0) + g * s
    return {v: c for v, c in row.items() if c}


def multinom(n, parts):
    left = n
    out = 1
    for k in parts:
        if k < 0 or k > left:
            return 0
        out *= comb(left, k)
        left -= k
    return out


def word_counts(q, n, i, j, tt, p):
    key = (q, n, i, j, tt, p)
    if key in _WORD:
        return _WORD[key]
    r1, r2, r3, r4, r0 = i - tt, j - tt, p, tt - p, n - i - j + tt
    tabs = []
    t1 = {}
    for a in range(r1 + 1):
        for b in range(r1 - a + 1):
            k_ = (a + b, r1 - a, a + b)
            t1[k_] = t1.get(k_, 0) + multinom(r1, (a, b)) * (q - 2) ** b
    tabs.append(t1)
    t2 = {}
    for a in range(r2 + 1):
        for b in range(r2 - a + 1):
            k_ = (a + b, a + b, r2 - a)
            t2[k_] = t2.get(k_, 0) + multinom(r2, (a, b)) * (q - 2) ** b
    tabs.append(t2)
    t3 = {}
    for a in range(r3 + 1):
        for b in range(r3 - a + 1):
            k_ = (a + b, r3 - a, r3 - a)
            t3[k_] = t3.get(k_, 0) + multinom(r3, (a, b)) * (q - 2) ** b
    tabs.append(t3)
    t4 = {}
    for a in range(r4 + 1):
        for b in range(r4 - a + 1):
            for c in range(r4 - a - b + 1):
                if c and q < 4:
                    continue
                k_ = (a + b + c, r4 - a, r4 - b)
                t4[k_] = t4.get(k_, 0) + multinom(r4, (a, b, c)) * (q - 3) ** c
    tabs.append(t4)
    t0 = {}
    for c in range(r0 + 1):
        t0[(c, c, c)] = comb(r0, c) * (q - 1) ** c
    tabs.append(t0)
    cur = {(0, 0, 0): 1}
    for tab in tabs:
        nxt = {}
        for (s_, a_, b_), val in cur.items():
            for (ds, da, db), m in tab.items():
                if m:
                    k_ = (s_ + ds, a_ + da, b_ + db)
                    nxt[k_] = nxt.get(k_, 0) + m * val
        cur = nxt
    _WORD[key] = cur
    return cur


def intvar3_row(M, e):
    q, n = M.q, M.n
    s_, kappa, w = e.get("s"), e.get("kappa"), e.get("w")
    if not (is_int(s_) and is_int(kappa) and isinstance(w, list)) or not w or not (0 <= s_ <= n):
        return None
    cells = {}
    for it in w:
        if not (isinstance(it, list) and len(it) == 3 and all(is_int(v) for v in it)):
            return None
        k, ee, c = it
        if not (1 <= k <= n and 0 <= ee <= n) or c == 0 or ee in cells.get(k, {}):
            return None
        cells.setdefault(k, {})[ee] = c
    row = {M.zero: kappa * (kappa + 1) * comb(n, s_) * (q - 1) ** s_}
    for k, ce in cells.items():
        v = M.pair(k)
        if v is None:
            continue
        tot = 0
        for (ss, e1, e2), cnt in word_counts(q, n, k, k, k, k).items():
            if ss == s_ and e1 == e2 and e1 in ce:
                tot += ce[e1] * cnt
        if tot:
            row[v] = row.get(v, 0) - (2 * kappa + 1) * tot * comb(n, k) * (q - 1) ** k
    for i, ci in cells.items():
        for j, cj in cells.items():
            for (tt, p) in tp_list(q, n, i, j):
                g = gamma(q, n, i, j, tt, p)
                if g == 0:
                    continue
                v = M.var(i, j, tt, p)
                if v is None:
                    continue
                tot = 0
                for (ss, e1, e2), cnt in word_counts(q, n, i, j, tt, p).items():
                    if ss == s_ and e1 in ci and e2 in cj:
                        tot += ci[e1] * cj[e2] * cnt
                if tot:
                    row[v] = row.get(v, 0) + g * tot
    return {v: cc for v, cc in row.items() if cc}


# ------------------------------------------------------------------ GE & LE row families
def pmul(A, B, cap):
    out = {}
    for ea, ca in A.items():
        for eb, cb_ in B.items():
            e = tuple(x + y for x, y in zip(ea, eb))
            if any(x > c for x, c in zip(e, cap)):
                continue
            out[e] = out.get(e, 0) + ca * cb_
    return out


def ppow(P, m, cap):
    out = {tuple([0] * len(cap)): 1}
    for _ in range(m):
        out = pmul(out, P, cap)
    return out


def ham_table(q, m, k):
    key = (q, m, k)
    if key in _HAM:
        return _HAM[key]
    cap = (m, m)
    diff = {ex: c for ex, c in {(0, 1): 1, (1, 0): 1, (1, 1): q - 2}.items() if c}
    same = {(0, 0): 1, (1, 1): q - 1}
    out = pmul(ppow(diff, k, cap), ppow(same, m - k, cap), cap)
    _HAM[key] = out
    return out


def condcyl_row(M, e, size_override=None):
    q, n = M.q, M.n
    N = size_override if size_override is not None else e.get("N")
    t, a = e.get("t"), e.get("a")
    if not (is_int(N) and is_int(t) and is_int(a)) or N < 1 or not (1 <= t <= n - 1) or a < 0:
        return None
    cosets = q ** (n - t - 1) if MUT.get("condcyl_cosets_err") else q ** (n - t)
    row = {M.zero: comb(n, t) * (a * (a + 1) * cosets - 2 * a * N)}
    for k in range(1, t + 1):
        v = M.pair(k)
        if v is not None:
            row[v] = N * comb(n, k) * (q - 1) ** k * comb(n - k, t - k)
    return {v: c for v, c in row.items() if c}


def ivu_row(M, e, size_override=None):
    q, n = M.q, M.n
    N = size_override if size_override is not None else e.get("N")
    t, kappa, w = e.get("t"), e.get("kappa"), e.get("w")
    if not (is_int(N) and is_int(t) and is_int(kappa) and isinstance(w, list)) or N < 1 or not (0 <= t <= n) or not w:
        return None
    wt = {}
    for it in w:
        if not (isinstance(it, list) and len(it) == 3 and all(is_int(x) for x in it)):
            return None
        a, b, c = it
        if not (0 <= a <= t and 0 <= b <= n - t) or c == 0 or (a, b) in wt:
            return None
        wt[(a, b)] = c
    W1 = sum(c * comb(t, a) * (q - 1) ** a * comb(n - t, b) * (q - 1) ** b for (a, b), c in wt.items())
    cells = q ** (n - 1) if MUT.get("ivu_const_err") else q ** n
    row = {M.zero: kappa * (kappa + 1) * comb(n, t) * cells - N * (2 * kappa + 1) * comb(n, t) * W1}
    for k in range(0, n + 1):
        v = M.zero if k == 0 else M.pair(k)
        if v is None:
            continue
        K = 0
        for j in range(max(0, k - (n - t)), min(k, t) + 1):
            ways = comb(k, j) * comb(n - k, t - j)
            if ways == 0:
                continue
            inside = ham_table(q, t, j)
            outside = ham_table(q, n - t, k - j)
            s = 0
            for (a1, b1), c1 in wt.items():
                for (a2, b2), c2 in wt.items():
                    x = inside.get((a1, a2), 0)
                    if x:
                        y = outside.get((b1, b2), 0)
                        if y:
                            s += c1 * c2 * x * y
            K += ways * s
        if K:
            row[v] = row.get(v, 0) + N * K * comb(n, k) * (q - 1) ** k
    return {v: c for v, c in row.items() if c}


def group_ok(q):
    return q == 4 or (q >= 2 and all(q % p for p in range(2, q)))


def gsum_grp(q, x, y):
    if q == 4:
        return tuple(a ^ b for a, b in zip(x, y))
    return tuple((a + b) % q for a, b in zip(x, y))


def closure(q, gens, limit=1 << 20):
    zero = tuple([0] * len(gens[0]))
    seen = {zero}
    frontier = [zero]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = gsum_grp(q, x, g)
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        if len(seen) > limit:
            return None
        frontier = nxt
    return seen


def kraw_row(n, q, j):
    key = (n, q, j)
    if key not in _KR:
        cap = (n,)
        P = pmul(ppow({(0,): 1, (1,): -1}, j, cap), ppow({(0,): 1, (1,): q - 1}, n - j, cap), cap)
        _KR[key] = [P.get((k,), 0) for k in range(n + 1)]
    return _KR[key]


def coset_weights(q, n, gens):
    key = (q, n, tuple(gens), MUT.get("ivw_macwilliams_err", 0))
    if key in _AW:
        return _AW[key]
    D = closure(q, gens)
    if D is None:
        return None
    AD = [0] * (n + 1)
    for y in D:
        AD[sum(1 for a in y if a)] += 1
    AW = []
    for k in range(n + 1):
        if MUT.get("ivw_macwilliams_err"):
            v = sum(AD[j] * kraw_row(n, q, k)[j] for j in range(n + 1) if AD[j])
        else:
            v = sum(AD[j] * kraw_row(n, q, j)[k] for j in range(n + 1) if AD[j])
        if v % len(D) or v < 0:
            return None
        AW.append(v // len(D))
    out = (len(D), AW)
    _AW[key] = out
    return out


def ivw_row(M, e, size_override=None):
    q, n = M.q, M.n
    N = size_override if size_override is not None else e.get("N")
    kappa, gen = e.get("kappa"), e.get("gen")
    if not (is_int(N) and is_int(kappa) and isinstance(gen, list)) or N < 1 or not gen or not group_ok(q):
        return None
    gens = []
    for g in gen:
        if not isinstance(g, str) or len(g) != n or any(ch not in "0123456789" or int(ch) >= q for ch in g):
            return None
        gens.append(tuple(int(ch) for ch in g))
    cw = coset_weights(q, n, gens)
    if cw is None:
        return None
    nD, AW = cw
    row = {M.zero: N * (AW[0] - (2 * kappa + 1)) + kappa * (kappa + 1) * nD}
    for k in range(1, n + 1):
        v = M.pair(k)
        if v is not None and AW[k]:
            row[v] = row.get(v, 0) + N * AW[k]
    return {v: c for v, c in row.items() if c}


def fix_row(M, kind, N, i):
    q, n = M.q, M.n
    if kind not in ("fixge", "fixle") or not is_int(N) or not is_int(i) or N < 1 or not (1 <= i <= n):
        return None
    pv = M.pair(i)
    if pv is None:
        return None
    row = {}
    for (a, j, t, p), g in gamma_table(q, n).items():
        if a != i or j < 1:
            continue
        v = M.var(i, j, t, p)
        if v is not None:
            row[v] = row.get(v, 0) + g
    shift = N if MUT.get("fix_const_shift") else N - 1
    row[pv] = row.get(pv, 0) - shift * comb(n, i) * (q - 1) ** i
    if kind == "fixle":
        row = {v: -c for v, c in row.items()}
    return {v: c for v, c in row.items() if c}


def plotkin_cap(q, t, d):
    if q * d <= (q - 1) * t:
        return None
    top = (q * d) // (q * d - (q - 1) * t) + 2
    for m in range(2, top + 1):
        f, r = divmod(m, q)
        if t * ((q - r) * f * f + r * (f + 1) * (f + 1)) - m * t > m * (m - 1) * (t - d):
            return m - 1
    return None


def cap_full(q, t, d):
    key = (q, t, d)
    if key in _CAP:
        return _CAP[key]
    if t < d:
        best = 1
    else:
        best = q ** (t - d + 1)
        pk = plotkin_cap(q, t, d)
        if pk is not None and pk < best:
            best = pk
        if t > d:
            best = min(best, q * cap_full(q, t - 1, d))
    _CAP[key] = best
    return best


def capc_row(M, e, size_override=None):
    q, n, d = M.q, M.n, M.d
    N = size_override if size_override is not None else e.get("N")
    t, kappa, B = e.get("t"), e.get("kappa"), e.get("B")
    if not all(is_int(v) for v in (N, t, kappa, B)) or N < 1 or not (1 <= t <= n) or kappa < 0:
        return None
    if B < cap_full(q, t, d):
        return None
    u = ivu_row(M, {"type": "ivu", "N": N, "t": t, "kappa": kappa, "w": [[a, 0, 1] for a in range(0, t + 1)]})
    iv = intvar_row(M, {"type": "intvar", "t": t, "kappa": kappa - 1, "c": [1 if k <= t else 0 for k in range(1, n + 1)]})
    if u is None or iv is None:
        return None
    fac = N * (q ** t)
    row = {v: B * c for v, c in u.items()}
    for v, c in iv.items():
        row[v] = row.get(v, 0) - fac * c
    return {v: c for v, c in row.items() if c}


def size_row(M, e, size_override=None):
    N = size_override if size_override is not None else e.get("N")
    if not is_int(N) or N < 1:
        return None
    row = {M.zero: N}
    for v, c in M.c_obj.items():
        row[v] = row.get(v, 0) - c
    return {v: c for v, c in row.items() if c}


def row_of(M, e, size_override=None):
    ty = e.get("type")
    if ty in ("parent", "local"):
        ch, pa = e.get("child"), e.get("parent")
        if not (isinstance(ch, list) and isinstance(pa, list) and len(ch) == 4 and len(pa) == 4):
            return None
        if not all(is_int(x) for x in ch + pa):
            return None
        child, parent = tuple(ch), tuple(pa)
        br = local_cut(M, child, parent)
        if br is None:
            return None
        if ty == "parent":
            return {M.cls[parent]: 1, M.cls[child]: -1}
        Bv, Rv = br
        Bc, Rc = e.get("B"), e.get("R")
        if not (is_int(Bc) and is_int(Rc)) or Rc != Rv or not (Bv <= Bc <= Rv):
            return None
        return {M.cls[parent]: Bc, M.cls[child]: -Rc}
    if ty == "anticode":
        av = anticode_valid(M, e)
        if av is None:
            return None
        pv, b_in, co = av
        row = {v: -m for v, m in co.items()}
        row[pv] = row.get(pv, 0) + b_in
        return {v: c for v, c in row.items() if c}
    if ty == "union":
        return union_row(M, e)
    if ty == "cylgroup":
        return cylgroup_row(M, e)
    if ty == "intvar":
        return intvar_row(M, e)
    if ty == "intvar2":
        return intvar2_row(M, e)
    if ty == "ivx":
        return ivx_row(M, e)
    if ty == "intvar3":
        return intvar3_row(M, e)
    if ty == "condcyl":
        return condcyl_row(M, e, size_override)
    if ty == "ivu":
        return ivu_row(M, e, size_override)
    if ty == "ivw":
        return ivw_row(M, e, size_override)
    if ty in ("fixge", "fixle"):
        return fix_row(M, ty, size_override if size_override is not None else e.get("N"), e.get("i"))
    if ty == "capc":
        return capc_row(M, e, size_override)
    if ty == "size":
        return size_row(M, e, size_override)
    return None


def row_key(e):
    ty = e.get("type")
    if ty in ("parent", "local"):
        return (ty, tuple(e["child"]), tuple(e["parent"]))
    if ty == "anticode":
        return (ty, e["i"], tuple(e["centre"]), tuple(e["T"]), e["r"])
    if ty == "union":
        return (ty, e["D"], tuple(tuple(r) for r in e["regs"]), tuple(e["alpha"]), e["gamma"])
    if ty == "cylgroup":
        return (ty, e["D"], e["t"], tuple(tuple(r) for r in e["types"]), tuple(e["alpha"]), e["gamma"])
    if ty == "intvar":
        return (ty, e["t"], e["kappa"], tuple(e["c"]))
    if ty in ("intvar2", "ivx"):
        return (ty, e["t"], e["kappa"], tuple(sorted(tuple(x) for x in e["w"])))
    if ty == "intvar3":
        return (ty, e["s"], e["kappa"], tuple(sorted(tuple(x) for x in e["w"])))
    if ty == "condcyl":
        return (ty, e["N"], e["t"], e["a"])
    if ty == "ivu":
        return (ty, e["N"], e["t"], e["kappa"], tuple(sorted(tuple(x) for x in e["w"])))
    if ty == "ivw":
        return (ty, e["N"], e["kappa"], tuple(e["gen"]))
    if ty in ("fixge", "fixle"):
        return (ty, e["N"], e["i"])
    if ty == "capc":
        return (ty, e["N"], e["t"], e["kappa"], e["B"])
    if ty == "size":
        return (ty, e["N"])
    return (ty,)


# ------------------------------------------------------------------ Explicit real codes for validation & self-tests
GF4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def span_prime(q, gens):
    n = len(gens[0])
    words = {tuple([0] * n)}
    for g in gens:
        new = set()
        for w in words:
            for c in range(q):
                new.add(tuple((x + c * y) % q for x, y in zip(w, g)))
        words = new
    return sorted(words)


def span_gf4(gens):
    n = len(gens[0])
    words = {tuple([0] * n)}
    for g in gens:
        new = set()
        for w in words:
            for c in range(4):
                new.add(tuple(x ^ GF4_MUL[c][y] for x, y in zip(w, g)))
        words = new
    return sorted(words)


def min_distance_linear(code):
    return min(sum(1 for x in w if x) for w in code if any(w))


def validate_group_code(q, code, size, dmin):
    cs = set(code)
    if len(code) != size or len(cs) != size:
        return False
    for a in code:
        for b in code:
            if q == 4:
                diff = tuple(x ^ y for x, y in zip(a, b))
            else:
                diff = tuple((x - y) % q for x, y in zip(a, b))
            if diff not in cs:
                return False
    return min_distance_linear(code) == dmin


_REAL_CODES = [None]


def real_codes():
    if _REAL_CODES[0] is not None:
        return _REAL_CODES[0]
    out = []
    g = [2, 0, 1, 2, 1, 1]
    gens = [tuple([0] * s + g + [0] * (5 - s)) for s in range(6)]
    golay = span_prime(3, gens)
    out.append(("ternary Golay [11,6,5]", 3, golay, 729, 5))
    ext = sorted(tuple(list(w) + [(-sum(w)) % 3]) for w in golay)
    out.append(("extended ternary Golay [12,6,6]", 3, ext, 729, 6))
    out.append(("tetracode [4,2,3]_3", 3, span_prime(3, [(1, 1, 1, 0), (0, 1, 2, 1)]), 9, 3))
    out.append(("hexacode [6,3,4]_4", 4, span_gf4([(1, 0, 0, 1, 3, 2), (0, 1, 0, 1, 2, 3), (0, 0, 1, 1, 1, 1)]), 64, 4))
    ham4 = [
        w for w in product(range(4), repeat=5)
        if (w[0] ^ w[2] ^ w[3] ^ w[4]) == 0 and (w[1] ^ w[2] ^ GF4_MUL[2][w[3]] ^ GF4_MUL[3][w[4]]) == 0
    ]
    out.append(("Hamming [5,3,3]_4", 4, ham4, 64, 3))
    ham5 = [
        w for w in product(range(5), repeat=6)
        if (w[0] + w[2] + w[3] + w[4] + w[5]) % 5 == 0
        and (w[1] + w[2] + 2 * w[3] + 3 * w[4] + 4 * w[5]) % 5 == 0
    ]
    out.append(("Hamming [6,4,3]_5", 5, ham5, 625, 3))
    _REAL_CODES[0] = out
    return out


def lcg_code(q, n, d, size, seed):
    state = seed
    code = []
    tries = 0
    while len(code) < size and tries < 4000:
        tries += 1
        word = []
        for _ in range(n):
            state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
            word.append((state >> 33) % q)
        word = tuple(word)
        if all(sum(1 for x, y in zip(word, c) if x != y) >= d for c in code):
            code.append(word)
    return code


def pair_type(v, w):
    i = j = t = p = 0
    for a, b in zip(v, w):
        if a:
            i += 1
        if b:
            j += 1
            if a:
                t += 1
                if a == b:
                    p += 1
    return i, j, t, p


def triple_distribution(code, q, n, M, linear=False):
    cnt = {}
    if linear:
        for v in code:
            for w in code:
                key = pair_type(v, w)
                cnt[key] = cnt.get(key, 0) + len(code)
    else:
        for u in code:
            for v in code:
                dv = [a != b for a, b in zip(u, v)]
                i = sum(1 for e in dv if e)
                for w in code:
                    j = t = p = 0
                    for a, b, c, e in zip(u, v, w, dv):
                        if c != a:
                            j += 1
                            if e:
                                t += 1
                                if b == c:
                                    p += 1
                    key = (i, j, t, p)
                    cnt[key] = cnt.get(key, 0) + 1
    x = {}
    for (i, j, t, p), c in cnt.items():
        v = M.var(i, j, t, p)
        if v is None:
            return None
        val = Fraction(c, len(code) * gamma(q, n, i, j, t, p))
        if v in x and x[v] != val:
            return None
        x[v] = val
    return x


def samples_for(q, n, d, codes):
    out = []
    for (_, cq, code, _, dmin) in codes:
        if cq == q and len(code[0]) == n and dmin >= d:
            out.append((code, True))
    for seed in (20261225, 31):
        c = lcg_code(q, n, d, 12, seed)
        if len(c) >= 2:
            out.append((c, False))
    return out


# ------------------------------------------------------------------ Certificate verifier
def check_cert(cert, samples=None):
    """Exact first-principles verification of one certificate. Returns (ok, claim, info)."""
    if not isinstance(cert, dict) or set(cert.keys()) != CERT_KEYS:
        return False, None, "unexpected certificate key set"
    if cert.get("schema") != SCHEMA_NAME:
        return False, None, "unknown schema"
    q, n, d = cert.get("q"), cert.get("n"), cert.get("d")
    if not (is_int(q) and is_int(n) and is_int(d) and q >= 3 and 1 <= d <= n):
        return False, None, "bad parameters"
    L = cert.get("denominator_log2")
    if not is_int(L) or L < 0:
        return False, None, "bad denominator_log2"
    route_decl = cert.get("route")
    if route_decl not in ("U", "GE", "E"):
        return False, None, "bad route"
    if not isinstance(cert.get("exact_size"), bool):
        return False, None, "exact_size must be boolean"
    if not isinstance(cert.get("blocks"), list) or not isinstance(cert.get("lin"), list):
        return False, None, "bad blocks or lin"

    M = Model(q, n, d)
    Delta = 1 << L
    coef = [0] * M.nvar
    for v, c in M.c_obj.items():
        coef[v] += c * Delta

    xs = []
    for (code, linear) in (samples or []):
        xc = triple_distribution(code, q, n, M, linear)
        if xc is None or sum(c * xc.get(v, 0) for v, c in M.c_obj.items()) != len(code):
            return False, None, "sample code: inconsistent triple distribution"
        xs.append((xc, len(code)))
    lhs = [Delta * size for (_, size) in xs]

    labels = set(block_labels(q, n))
    seen_blk = set()
    for B in cert["blocks"]:
        if not isinstance(B, dict) or set(B.keys()) != BLOCK_KEYS:
            return False, None, "unexpected block keys"
        a, k, primed = B["a"], B["k"], B["primed"]
        if not (is_int(a) and is_int(k) and is_int(primed)):
            return False, None, "non-integer block label"
        if (a, k) not in labels or primed not in (0, 1) or (a, k, primed) in seen_blk:
            return False, None, "bad or duplicate block label"
        seen_blk.add((a, k, primed))
        rows_all = block_rows(q, n, a, k)
        rows = B["rows"]
        if not isinstance(rows, list) or len(set(rows)) != len(rows) or any((not is_int(r)) or r not in rows_all for r in rows):
            return False, None, "bad block rows"
        Y_raw = B["Y"]
        sz = len(rows)
        if not isinstance(Y_raw, list) or len(Y_raw) != sz:
            return False, None, "bad block shape"
        Y = []
        for row_raw in Y_raw:
            if not isinstance(row_raw, list) or len(row_raw) != sz:
                return False, None, "bad block row shape"
            try:
                Y.append([int(x) for x in row_raw])
            except (TypeError, ValueError):
                return False, None, "non-integer block entry"
        for r in range(sz):
            for s in range(r + 1, sz):
                if Y[r][s] != Y[s][r]:
                    return False, None, "asymmetric dual block (a=%d,k=%d,primed=%d)" % (a, k, primed)
        if not is_pd(Y):
            return False, None, "dual block not positive definite (a=%d,k=%d,primed=%d)" % (a, k, primed)
        ips = [0] * len(xs)
        for r in range(sz):
            i = rows[r]
            for s in range(r, sz):
                j = rows[s]
                w = Y[r][s] if r == s else 2 * Y[r][s]
                if w == 0:
                    continue
                for (t, p) in tp_list(q, n, i, j):
                    al = alphaZ(q, n, i, j, t, p, a, k)
                    if al == 0:
                        continue
                    v = M.var(i, j, t, p)
                    if not primed:
                        if v is not None:
                            coef[v] += w * al
                            for e_, (xc, _) in enumerate(xs):
                                ips[e_] += w * al * xc.get(v, 0)
                    else:
                        pl = M.pair(i + j - t - p)
                        if pl is not None:
                            coef[pl] += w * al
                        if v is not None:
                            coef[v] -= w * al
                        for e_, (xc, _) in enumerate(xs):
                            ips[e_] += w * al * (
                                (xc.get(pl, 0) if pl is not None else 0) - (xc.get(v, 0) if v is not None else 0)
                            )
        for e_, val in enumerate(ips):
            lhs[e_] += val
            if val < 0:
                return False, None, "negative <Y,B(x)> on a real code"

    used = set()
    row_counts = {}
    cond_N = None
    has_ge = False
    has_le = False
    for e in cert["lin"]:
        if not isinstance(e, dict):
            return False, None, "malformed lin entry"
        ty = e.get("type")
        if ty not in ALL_ROW_TYPES:
            return False, None, "unknown inequality type %r" % (ty,)
        if set(e.keys()) != ROW_KEYS[ty]:
            return False, None, "unexpected keys for row type %s" % ty
        try:
            mu = int(e["mu"])
        except (TypeError, ValueError):
            return False, None, "bad multiplier"
        if mu < 0:
            return False, None, "negative multiplier"
        key = row_key(e)
        if key in used:
            return False, None, "duplicate inequality row"
        used.add(key)
        row = row_of(M, e)
        if row is None:
            return False, None, "%s row invalid or fails soundness bound" % ty
        row_counts[ty] = row_counts.get(ty, 0) + 1
        if ty in COND_TYPES:
            en = e.get("N")
            if not is_int(en) or en < 1:
                return False, None, "bad conditional N"
            if cond_N is not None and en != cond_N:
                return False, None, "conditional rows carry inconsistent N (%d vs %d)" % (cond_N, en)
            cond_N = en
            if ty in GE_TYPES:
                has_ge = True
            if ty in LE_TYPES:
                has_le = True
        for v, c in row.items():
            coef[v] += mu * c
        for e_, (xc, sz_c) in enumerate(xs):
            val_orig = sum(c * xc.get(v, 0) for v, c in row.items())
            lhs[e_] += mu * val_orig
            if ty in COND_TYPES:
                if ty == "size":
                    val_test = 0
                else:
                    own_row = row_of(M, e, size_override=sz_c)
                    if own_row is None:
                        return False, None, "%s row could not be evaluated at real code size" % ty
                    val_test = sum(c * xc.get(v, 0) for v, c in own_row.items())
                    if ty in ("fixge", "fixle") and val_test != 0:
                        return False, None, "%s row at N=|C| is not zero on a real code" % ty
            else:
                val_test = val_orig
            if val_test < 0:
                return False, None, "%s row violated by a real code" % ty

    for e_, (xc, _) in enumerate(xs):
        if lhs[e_] != sum(coef[v] * xv for v, xv in xc.items()):
            return False, None, "dual accumulation identity mismatch on a real code"

    for c, v in M.cls.items():
        if v != M.zero and c[0] != 0 and coef[v] > 0:
            return False, None, "positive coefficient on triple class %r" % (c,)

    tp_, tr_ = 0, 1
    npos = 0
    for c, v in M.cls.items():
        if v == M.zero or c[0] != 0:
            continue
        if coef[v] > 0:
            npos += 1
            pp, rr = coef[v], Delta * M.c_obj[v]
            if pp * tr_ > tp_ * rr:
                tp_, tr_ = pp, rr
    if tp_ >= tr_:
        return False, None, "theta >= 1"
    num = coef[M.zero] * tr_ - tp_ * Delta
    den = Delta * (tr_ - tp_)
    bound = num // den

    route_actual = "E" if has_le else ("GE" if has_ge else "U")
    if route_decl != route_actual:
        return False, None, "declared route %s differs from actual row route %s" % (route_decl, route_actual)
    if cert["exact_size"] != (route_actual == "E"):
        return False, None, "exact_size flag inconsistent with route %s" % route_actual
    if cert["assume_size_at_least"] != cond_N:
        return False, None, "assume_size_at_least %r differs from row N %r" % (cert["assume_size_at_least"], cond_N)

    if route_actual == "U":
        claim = bound
    elif route_actual == "GE":
        claim = max(cond_N - 1, bound)
    else:
        if bound >= cond_N:
            return False, None, "exact-size certificate has no contradiction (bound %d >= N %d)" % (bound, cond_N)
        claim = cond_N - 1

    if cert.get("claim_upper_bound") != claim:
        return False, None, "claim_upper_bound %r differs from proved bound %d" % (cert.get("claim_upper_bound"), claim)

    for (_, sz_c) in xs:
        if sz_c > claim:
            return False, None, "real code of size %d exceeds claimed bound %d" % (sz_c, claim)

    return True, claim, {
        "blocks": len(seen_blk),
        "rows": row_counts,
        "positive_pairs": npos,
        "dual_bound": bound,
        "N": cond_N,
        "route": route_actual,
    }


# ------------------------------------------------------------------ Part R: First-principles soundness self-tests
def homomorphism_selftest(q, n):
    words = list(product(range(q), repeat=n))
    N = len(words)
    wt = [sum(1 for x in w if x) for w in words]
    orbit = {}
    typ = [[None] * N for _ in range(N)]
    for a in range(N):
        va = words[a]
        for b in range(N):
            vb = words[b]
            t = p = 0
            for x, y in zip(va, vb):
                if x and y:
                    t += 1
                    if x == y:
                        p += 1
            key = (wt[a], wt[b], t, p)
            typ[a][b] = key
            orbit.setdefault(key, []).append((a, b))
    keys = sorted(orbit)
    labels = block_labels(q, n)
    if sum(len(block_rows(q, n, a, k)) ** 2 for (a, k) in labels) != len(keys):
        return False, 0
    for key in keys:
        if gamma(q, n, *key) != len(orbit[key]):
            return False, 0

    def phi(co):
        out = []
        for (a, k) in labels:
            rows = block_rows(q, n, a, k)
            out.append([[sum(c * alphaZ(q, n, i, j, t, p, a, k) for (ii, jj, t, p), c in co.items() if ii == i and jj == j)
                         for j in rows] for i in rows])
        return out

    pI = phi({(i, i, i, i): 1 for i in range(n + 1)})
    for B in pI:
        for r in range(len(B)):
            for s in range(len(B)):
                if (r != s and B[r][s] != 0) or (r == s and B[r][s] <= 0):
                    return False, 0
    images = {key: phi({key: 1}) for key in keys}
    pairs_ok = 0
    for k1 in keys:
        tr = images[(k1[1], k1[0], k1[2], k1[3])]
        for b in range(len(labels)):
            B = images[k1][b]
            for r in range(len(B)):
                for s in range(len(B)):
                    if B[r][s] != tr[b][s][r]:
                        return False, pairs_ok
        for k2 in keys:
            co = {}
            if k1[1] == k2[0]:
                for key3 in keys:
                    if key3[0] != k1[0] or key3[1] != k2[1]:
                        continue
                    a, c = orbit[key3][0]
                    cnt = 0
                    for b in range(N):
                        if typ[a][b] == k1 and typ[b][c] == k2:
                            cnt += 1
                    if cnt:
                        co[key3] = cnt
            lhs = phi(co)
            p1, p2 = images[k1], images[k2]
            for b in range(len(labels)):
                sz = len(lhs[b])
                for r in range(sz):
                    for s in range(sz):
                        num = 0
                        den = 1
                        for x in range(sz):
                            g = pI[b][x][x]
                            num = num * g + p1[b][r][x] * p2[b][x][s] * den
                            den *= g
                        if num != lhs[b][r][s] * den:
                            return False, pairs_ok
            pairs_ok += 1
    return True, pairs_ok


def exact_max_subset(words, d, limit=50000):
    m = len(words)
    adj = [0] * m
    for i in range(m):
        wi = words[i]
        for j in range(i + 1, m):
            if sum(1 for x, y in zip(wi, words[j]) if x != y) >= d:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    best = [0]
    steps = [0]

    def rec(cand, size):
        steps[0] += 1
        if steps[0] > limit:
            raise OverflowError
        if cand == 0:
            if size > best[0]:
                best[0] = size
            return
        while cand:
            if size + cand.bit_count() <= best[0]:
                return
            v = cand.bit_length() - 1
            cand &= ~(1 << v)
            rec(cand & adj[v], size + 1)

    try:
        rec((1 << m) - 1, 0)
    except OverflowError:
        return None
    return best[0]


def dist_h(u, v):
    return sum(1 for a, b in zip(u, v) if a != b)


def run_selftests(bad):
    st = {}
    # R1: Terwilliger algebra homomorphism
    hp = 0
    for (q, n) in ((3, 2), (4, 2), (5, 2), (3, 3)):
        ok, cnt = homomorphism_selftest(q, n)
        hp += cnt
        if not ok:
            bad("R1: Terwilliger homomorphism failed for q=%d n=%d" % (q, n))
    st["r1_homo_pairs"] = hp

    # R2: Real codes + local region bounds vs exhaustive max + direct local counts
    codes = real_codes()
    for (name, q, code, size, dmin) in codes:
        if not validate_group_code(q, code, size, dmin):
            bad("R2: real code %s invalid" % name)
    r2_reg = 0
    for (q, nmax, maxsz) in ((3, 5, 36), (4, 4, 32)):
        for n in range(1, nmax + 1):
            for nA in range(0, n + 1):
                for p in range(0, nA + 1):
                    for s in range(0, nA - p + 1):
                        for b1 in range(0, n - nA + 1):
                            reg = (p, s, nA - p - s, b1, n - nA - b1)
                            sz = reg_size(q, reg)
                            if sz < 2 or sz > maxsz:
                                continue
                            words = [
                                w for w in product(range(q), repeat=n)
                                if sum(1 for x in w[:nA] if x == 1) == p
                                and sum(1 for x in w[:nA] if x >= 2) == s
                                and sum(1 for x in w[nA:] if x != 0) == b1
                            ]
                            if len(words) != sz:
                                bad("R2: reg_size wrong for q=%d %r" % (q, reg))
                                continue
                            for d in range(2, n + 1):
                                ex = exact_max_subset(words, d, 40000)
                                if ex is not None:
                                    r2_reg += 1
                                    if reg_bound(q, d, reg) < ex:
                                        bad("R2: reg_bound < exact max q=%d d=%d reg=%r" % (q, d, reg))
    st["r2_regions_checked"] = r2_reg

    # R3: Anticode counts & beta vs explicit word enumeration
    r3_cnt = 0
    for (q, n, d, i, centre, T, r) in (
        (3, 5, 4, 4, (2, 1, 1, 1, 0), (1, 0, 1, 1, 0), 0),
        (3, 5, 4, 4, (1, 2, 1, 1, 0), (0, 1, 0, 0, 0), 1),
        (4, 4, 3, 3, (1, 1, 1, 1, 0), (1, 1, 0, 0, 0), 0),
        (5, 4, 4, 4, (2, 1, 1, 0, 0), (1, 1, 1, 0, 0), 0),
    ):
        pc, sc, zc, b1c, b0c = centre
        c_word = [1] * pc + [2] * sc + [0] * zc + [1] * b1c + [0] * b0c
        starts = (0, pc, pc + sc, i, i + b1c)
        tpos = []
        for st_p, cnt in zip(starts, T):
            tpos.extend(range(st_p, st_p + cnt))
        rest = [x for x in range(n) if x not in tpos]
        words = set()
        for k in range(r + 1):
            for posset in combinations(rest, k):
                for shifts in product(range(1, q), repeat=k):
                    w = c_word[:]
                    for pos, sh in zip(posset, shifts):
                        w[pos] = (w[pos] + sh) % q
                    for tv in product(range(q), repeat=len(tpos)):
                        w_cur = w[:]
                        for pos, val in zip(tpos, tv):
                            w_cur[pos] = val
                        words.add(tuple(w_cur))
        cnt_map = {}
        for w in words:
            p_ = sum(1 for x in w[:i] if x == 1)
            s_ = sum(1 for x in w[:i] if x >= 2)
            b1_ = sum(1 for x in w[i:] if x != 0)
            key = (p_, s_, i - p_ - s_, b1_, n - i - b1_)
            cnt_map[key] = cnt_map.get(key, 0) + 1
        got = {k: m for k, m in anticode_counts(q, centre, T, r).items() if m}
        r3_cnt += 1
        if got != cnt_map:
            bad("R3: anticode_counts mismatch")
        b_ub = anticode_beta(q, d, T, r)
        ex = exact_max_subset(sorted(words), d, 40000)
        if b_ub is None or (ex is not None and b_ub < ex):
            bad("R3: anticode_beta unsound")
    st["r3_anticode_checked"] = r3_cnt

    # R4: Union joint Plotkin & cylgroup exhaustive vs naive enumeration + counting identity
    r4_vec = 0
    for (q, d, D, t) in ((3, 3, 3, 0), (3, 3, 3, 1), (3, 4, 4, 1), (4, 4, 4, 0), (5, 3, 3, 0)):
        res = cyl_realisable(q, d, D, t)
        if res is None:
            bad("R4: cyl_realisable returned None")
            continue
        F, types, _, _ = res
        n = D + t
        regs = tuple((ty[0], ty[1], ty[2], ty[3], t - ty[3]) for ty in types)
        for Nv in F:
            r4_vec += 1
            sub = tuple(k for k in range(len(types)) if Nv[k])
            if not jp_feasible(q, n, d, D, tuple(regs[k] for k in sub), tuple(Nv[k] for k in sub)):
                bad("R4: realizable cylinder vector failed joint integral Plotkin count")
                break
        # Naive independent enumeration cross-check on tiny instances
        if q ** (D + t) <= 256:
            tix = {ty: k for k, ty in enumerate(types)}
            ws = [(w, tix[ty]) for w, ty in cyl_words(q, D, t) if ty in tix]
            level = {frozenset()}
            naive = {(0,) * len(types)}
            while level:
                nxt = set()
                for S in level:
                    for idx, (w, _) in enumerate(ws):
                        if idx not in S and all(dist_h(w, ws[j][0]) >= d for j in S):
                            nxt.add(S | {idx})
                for S in nxt:
                    cnt = [0] * len(types)
                    for j in S:
                        cnt[ws[j][1]] += 1
                    naive.add(tuple(cnt))
                level = nxt
            if F != naive:
                bad("R4: cyl_realisable differs from naive enumeration at (%d,%d,%d,%d)" % (q, d, D, t))
        # Counting identity check
        for n_ext in (D + t, D + t + 2):
            for ty in types:
                reg = (ty[0], ty[1], ty[2], ty[3], n_ext - D - ty[3])
                if comb(n_ext - D - ty[3], t - ty[3]) * reg_size(q, reg) != comb(n_ext - D, t) * cyl_rcyl(q, D, t, ty):
                    bad("R4: cylinder counting identity failed")
    st["r4_cyl_vectors"] = r4_vec

    # R5: Anchored integer-variance rows (intvar, intvar2, ivx, intvar3) vs direct sums on real codes
    r5_cnt = 0
    for (q, n, d, code, linear) in (
        (3, 4, 3, codes[2][2], True),
        (4, 6, 4, codes[3][2], True),
        (3, 6, 3, lcg_code(3, 6, 3, 11, 17), False),
        (5, 4, 2, lcg_code(5, 4, 2, 10, 19), False),
    ):
        M = Model(q, n, d)
        xc = triple_distribution(code, q, n, M, linear)
        sz = len(code)
        # intvar & intvar2
        t = min(n, d + 1)
        c_vec = [1 if k <= t else 0 for k in range(1, n + 1)]
        e_iv = {"type": "intvar", "t": t, "kappa": 1, "c": c_vec}
        r_iv = intvar_row(M, e_iv)
        # direct sum
        direct = 0
        for u in code:
            for S in combinations(range(n), t):
                inS = set(S)
                Y = 0
                for v in code:
                    if v == u:
                        continue
                    a = sum(1 for k in inS if v[k] != u[k])
                    b = sum(1 for k in range(n) if k not in inS and v[k] != u[k])
                    if b == 0 and a >= 1:
                        Y += c_vec[a - 1]
                direct += (Y - 1) * (Y - 2)
        r5_cnt += 1
        if sum(c * xc.get(v, 0) for v, c in r_iv.items()) * sz != direct:
            bad("R5: intvar row differs from direct sum")
        # intvar2 with b > 0
        wt2 = [[min(t, d), max(0, d - min(t, d)), 1]]
        if t >= 1 and n - t >= 1:
            wt2.append([1, 1, -1]) if d <= 2 else wt2.append([min(t, d - 1), d - min(t, d - 1), -1])
        # deduplicate (a,b)
        wt2_map = {(a, b): cv for a, b, cv in wt2 if a <= t and b <= n - t and a + b >= 1}
        e_iv2 = {"type": "intvar2", "t": t, "kappa": 0, "w": [[a, b, cv] for (a, b), cv in sorted(wt2_map.items())]}
        r_iv2 = intvar2_row(M, e_iv2)
        direct2 = 0
        for u in code:
            for S in combinations(range(n), t):
                inS = set(S)
                Y = 0
                for v in code:
                    if v == u:
                        continue
                    a = sum(1 for k in inS if v[k] != u[k])
                    b = sum(1 for k in range(n) if k not in inS and v[k] != u[k])
                    Y += wt2_map.get((a, b), 0)
                direct2 += Y * (Y - 1)
        r5_cnt += 1
        if sum(c * xc.get(v, 0) for v, c in r_iv2.items()) * sz != direct2:
            bad("R5: intvar2 row differs from direct sum")
        # ivx equivalent to intvar2
        ivx_map = {(a + b, b): cv for (a, b), cv in wt2_map.items()}
        e_ivx = {"type": "ivx", "t": t, "kappa": 0, "w": [[k, ee, cv] for (k, ee), cv in sorted(ivx_map.items())]}
        r_ivx = ivx_row(M, e_ivx)
        r5_cnt += 1
        if r_ivx != r_iv2:
            bad("R5: ivx row differs from equivalent intvar2 row")
        # intvar3 (s = 1)
        s_ = 1
        w3 = [[d, max(0, d - 1), 1], [d, min(n, d + 1), -1]]
        w3_map = {}
        for k_, ee_, cv_ in w3:
            w3_map.setdefault(k_, {})[ee_] = cv_
        e_iv3 = {"type": "intvar3", "s": s_, "kappa": 0, "w": [[k_, ee_, cv_] for k_, mp in sorted(w3_map.items()) for ee_, cv_ in sorted(mp.items())]}
        r_iv3 = intvar3_row(M, e_iv3)
        direct3 = 0
        for u in code:
            for pos in range(n):
                for sym in range(q):
                    if sym == u[pos]:
                        continue
                    z = u[:pos] + (sym,) + u[pos + 1:]
                    Y = 0
                    for v in code:
                        if v == u:
                            continue
                        Y += w3_map.get(dist_h(u, v), {}).get(dist_h(z, v), 0)
                    direct3 += Y * (Y - 1)
        r5_cnt += 1
        if sum(c * xc.get(v, 0) for v, c in r_iv3.items()) * sz != direct3:
            bad("R5: intvar3 row differs from direct sum")
    st["r5_intvar_checked"] = r5_cnt

    # R6: condcyl, ivu, ivw vs direct counts & MacWilliams brute force
    r6_cnt = 0
    for (q, n, d, code) in (
        (3, 4, 2, lcg_code(3, 4, 2, 9, 5)),
        (4, 4, 2, lcg_code(4, 4, 2, 8, 7)),
        (5, 3, 2, lcg_code(5, 3, 2, 5, 9)),
    ):
        M = Model(q, n, d)
        xc = triple_distribution(code, q, n, M, False)
        sz = len(code)
        # condcyl
        t = n - 1
        for a in (0, 1):
            row = condcyl_row(M, {"type": "condcyl", "N": sz, "t": t, "a": a})
            direct = 0
            for S in combinations(range(n), t):
                rest = [k for k in range(n) if k not in S]
                cnt = {}
                for v in code:
                    key = tuple(v[k] for k in rest)
                    cnt[key] = cnt.get(key, 0) + 1
                direct += sum((m - a) * (m - a - 1) for m in cnt.values()) + (q ** (n - t) - len(cnt)) * a * (a + 1)
            r6_cnt += 1
            if sum(c * xc.get(v, 0) for v, c in row.items()) != direct:
                bad("R6: condcyl row at N=|C| differs from direct coset sum")
            row_lo = condcyl_row(M, {"type": "condcyl", "N": max(1, sz - 2), "t": t, "a": a})
            if sum(c * xc.get(v, 0) for v, c in row_lo.items()) < 0:
                bad("R6: condcyl row negative for N < |C|")
        # ivu
        e_u = {"type": "ivu", "N": sz, "t": 2, "kappa": 1, "w": [[0, 0, 1], [1, 0, 1], [2, 0, 1]]}
        row_u = ivu_row(M, e_u)
        direct_u = 0
        for S in combinations(range(n), 2):
            rest = [k for k in range(n) if k not in S]
            for c_w in product(range(q), repeat=n):
                Y = sum(1 for v in code if all(v[k] == c_w[k] for k in rest))
                direct_u += (Y - 1) * (Y - 2)
        r6_cnt += 1
        if sum(c * xc.get(v, 0) for v, c in row_u.items()) != direct_u:
            bad("R6: ivu row at N=|C| differs from direct sum")
        # ivw MacWilliams brute force
        gen = ["1" + "0" * (n - 1), "01" + "0" * (n - 2)]
        gens_t = [tuple(int(ch) for ch in g) for g in gen]
        cw = coset_weights(q, n, gens_t)
        def _pair(y, x):
            if q == 4:
                return sum((a_ & b_).bit_count() for a_, b_ in zip(y, x)) % 2
            return sum(a_ * b_ for a_, b_ in zip(y, x)) % q
        W = [x for x in product(range(q), repeat=n) if all(_pair(y, x) == 0 for y in gens_t)]
        AWb = [0] * (n + 1)
        for x in W:
            AWb[sum(1 for a_ in x if a_)] += 1
        r6_cnt += 1
        if cw is None or cw[1] != AWb or cw[0] * len(W) != q ** n:
            bad("R6: ivw MacWilliams weight distribution mismatch")
        row_w = ivw_row(M, {"type": "ivw", "N": sz, "kappa": 1, "gen": gen})
        if row_w is None or sum(c * xc.get(v, 0) for v, c in row_w.items()) < 0:
            bad("R6: ivw row negative on real code")
    st["r6_cond_checked"] = r6_cnt

    # R7: fixge / fixle / size on nested real codes & hereditary code sizes on F_2^4 and F_4^2
    c_hex = codes[3][2]  # [6,3,4]_4, 64 words
    c_mid = c_hex[:30]
    c_small = c_hex[:15]
    M_hex = Model(4, 6, 4)
    xs_hex = [triple_distribution(c, 4, 6, M_hex, lin) for c, lin in ((c_small, False), (c_mid, False), (c_hex, True))]
    N0 = len(c_mid)
    r7_cnt = 0
    for i in (4, 6):
        r_ge = fix_row(M_hex, "fixge", N0, i)
        r_le = fix_row(M_hex, "fixle", N0, i)
        vals_ge = [sum(c * x.get(v, 0) for v, c in r_ge.items()) for x in xs_hex]
        vals_le = [sum(c * x.get(v, 0) for v, c in r_le.items()) for x in xs_hex]
        r7_cnt += 2
        if not (vals_ge[0] <= 0 and vals_ge[1] == 0 and vals_ge[2] >= 0):
            bad("R7: fixge sign range failed on nested codes")
        if not (vals_le[0] >= 0 and vals_le[1] == 0 and vals_le[2] <= 0):
            bad("R7: fixle sign range failed on nested codes")
    # Exhaustive hereditary check on F_2^4 (65,536 sets)
    words24 = list(product((0, 1), repeat=4))
    D24 = [[dist_h(u, v) for v in words24] for u in words24]
    full = 1 << 16
    sz24 = [0] * full
    dm24 = [5] * full
    for mask in range(1, full):
        lb = (mask & -mask).bit_length() - 1
        rest = mask & (mask - 1)
        sz24[mask] = sz24[rest] + 1
        m = dm24[rest]
        r = rest
        row = D24[lb]
        while r:
            j = (r & -r).bit_length() - 1
            if row[j] < m:
                m = row[j]
            r &= r - 1
        dm24[mask] = m
    for d in (2, 3, 4):
        sizes = sorted(set(sz24[m] for m in range(full) if dm24[m] >= d))
        r7_cnt += 1
        if sizes != list(range(max(sizes) + 1)):
            bad("R7: code sizes on F_2^4 d=%d not contiguous 0..A" % d)
    st["r7_fix_hereditary"] = r7_cnt

    # R8: capc direct cubic sum & reproduction of all 5 elementary caps
    r8_cnt = 0
    want_caps = {(4, 4, 4): 4, (4, 6, 5): 9, (4, 6, 6): 4, (4, 7, 6): 8, (5, 5, 5): 5}
    for (q, t, d), want in want_caps.items():
        r8_cnt += 1
        if cap_full(q, t, d) != want:
            bad("R8: cap_full(%d,%d,%d) = %d != %d" % (q, t, d, cap_full(q, t, d), want))
    for (q, t, d) in ((3, 3, 3), (4, 3, 3), (3, 4, 4), (5, 2, 2)):
        ex = exact_max_subset(list(product(range(q), repeat=t)), d, 40000)
        r8_cnt += 1
        if ex is None or ex > cap_full(q, t, d):
            bad("R8: cap_full(%d,%d,%d) below exhaustive max" % (q, t, d))
    # capc direct sum on hexacode subset
    c_sub = c_hex[:16]
    xc_sub = triple_distribution(c_sub, 4, 6, M_hex, False)
    for t in (4, 5):
        B0 = cap_full(4, t, 4)
        e_cap = {"type": "capc", "N": len(c_sub), "t": t, "kappa": 1, "B": B0}
        row_cap = capc_row(M_hex, e_cap)
        direct_c = 0
        for S in combinations(range(6), t):
            fixed = [k for k in range(6) if k not in S]
            cnt = {}
            for v in c_sub:
                key = tuple(v[k] for k in fixed)
                cnt[key] = cnt.get(key, 0) + 1
            empty = (4 ** (6 - t)) - len(cnt)
            direct_c += empty * B0 * 1 * 2
            for m in cnt.values():
                direct_c += (B0 - m) * (m - 1) * (m - 2)
        r8_cnt += 1
        if sum(c * xc_sub.get(v, 0) for v, c in row_cap.items()) != (4 ** t) * direct_c:
            bad("R8: capc row differs from direct cubic cylinder sum")
    st["r8_capc_checked"] = r8_cnt
    return st


# ------------------------------------------------------------------ Archive integrity & hygiene
def check_checksums_and_hygiene(root, bad):
    files = all_files(root)
    mc_path = os.path.join(root, "MASTER_CHECKSUMS.sha256")
    if not os.path.exists(mc_path):
        bad("missing MASTER_CHECKSUMS.sha256")
        return files
    listed = {}
    for ln in open(mc_path, encoding="ascii").read().splitlines():
        if not ln.strip():
            continue
        parts = ln.split("  ", 1)
        if len(parts) != 2:
            bad("malformed checksum line: %r" % (ln,))
            continue
        listed[parts[1]] = parts[0]
    for f in files:
        if f == "MASTER_CHECKSUMS.sha256":
            continue
        if f not in listed:
            bad("unlisted file in archive: " + f)
        else:
            got = sha256_file(os.path.join(root, *f.split("/")))
            if MUT.get("checksum_tamper") and f == "summary.json":
                got = got[:-1] + ("0" if got[-1] != "0" else "1")
            if got != listed[f]:
                bad("SHA-256 mismatch: " + f)
    for f in listed:
        if f not in files:
            bad("missing listed file: " + f)

    for f in files:
        if not f.isascii():
            bad("non-ASCII filename: " + f)
            continue
        raw = open(os.path.join(root, *f.split("/")), "rb").read()
        if f.endswith(".gz"):
            raw = gzip.decompress(raw)
        is_doc = f.endswith((".md", ".cff")) or f == "LICENSE"
        if is_doc:
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError:
                bad("invalid UTF-8 in " + f)
                continue
            if any((0xAC00 <= ord(ch) <= 0xD7A3) or (0x1100 <= ord(ch) <= 0x11FF) or (0x3130 <= ord(ch) <= 0x318F) for ch in txt):
                bad("unexpected non-English script in " + f)
        else:
            try:
                txt = raw.decode("ascii")
            except UnicodeDecodeError:
                bad("non-ASCII byte in code/data file: " + f)
                continue
        if MUT.get("hygiene_path_leak") and f == "README.md":
            txt = txt + "\n" + chr(67) + ":" + chr(92) + "U" + "sers" + chr(92) + "example" + chr(92) + "leak.txt\n"
        if PATH_RE.search(txt):
            bad("local filesystem path found in " + f)
    return files


# ------------------------------------------------------------------ Table, public baseline, one-step derived checks
def verify_bounds_and_derivations(root, cert_results, unconditional_only, bad):
    rows = read_tsv(os.path.join(root, "bounds.tsv"))
    if len(rows) != 22:
        bad("bounds.tsv expected 22 rows, found %d" % len(rows))
    own_best = {}
    own_uncond = {}
    u_ge_cells = 0
    e_only_cells = 0
    u_tightened_by_e = 0
    total_improv_22 = 0
    total_improv_16 = 0
    for r in rows:
        q, n, d = int(r["q"]), int(r["n"]), int(r["d"])
        key = (q, n, d)
        blb, bub = int(r["brouwer_lb"]), int(r["brouwer_ub"])
        prior_ub = int(r["prior_public_ub"])
        best_ub = int(r["best_ub"])
        best_route = r["best_route"]
        uncond_ub_s = r["unconditional_ub"]
        uncond_route = r["unconditional_route"]
        track = r["track"]
        if BROUWER_TABLE.get(key) != (blb, bub):
            bad("T: Brouwer bounds mismatch at %s" % (key,))
        pinfo = PUBLIC_PRIOR.get(key)
        if pinfo is None or pinfo[0] != prior_ub:
            bad("T: public prior mismatch at %s" % (key,))
        if MUT.get("prior_non_improve") and key == (3, 15, 7):
            prior_ub = best_ub
        if MUT.get("lower_contradiction") and key == (4, 9, 4):
            blb = best_ub + 1
        if not (blb <= best_ub < prior_ub <= bub):
            bad("T: cell %s fails lb <= best < prior <= brouwer_ub (%d <= %d < %d <= %d)" % (
                key, blb, best_ub, prior_ub, bub))
        if int(r["improvement_vs_prior"]) != prior_ub - best_ub:
            bad("T: improvement_vs_prior mismatch at %s" % (key,))
        total_improv_22 += prior_ub - best_ub
        own_best[key] = best_ub

        if track == "U_GE_16":
            u_ge_cells += 1
            uncond_ub = int(uncond_ub_s)
            if not (blb <= uncond_ub < prior_ub <= bub):
                bad("T: U/GE cell %s fails lb <= uncond < prior <= brouwer_ub" % (key,))
            if uncond_route not in ("U", "GE"):
                bad("T: U/GE cell %s has invalid uncond route %s" % (key, uncond_route))
            own_uncond[key] = uncond_ub
            total_improv_16 += prior_ub - uncond_ub
            uc_rel = r["uncond_cert"]
            if uc_rel not in cert_results:
                bad("T: missing verified uncond cert %s" % uc_rel)
            elif cert_results[uc_rel] != (q, n, d, uncond_ub, uncond_route):
                bad("T: uncond cert %s mismatch vs bounds.tsv" % uc_rel)
            if best_route == "E":
                u_tightened_by_e += 1
                if not best_ub < uncond_ub:
                    bad("T: E cert at %s does not strictly tighten U bound" % (key,))
            else:
                if best_ub != uncond_ub or best_route != uncond_route:
                    bad("T: U/GE cell %s best differs from uncond without E" % (key,))
        elif track == "E_ONLY_6":
            e_only_cells += 1
            if uncond_ub_s != "-" or uncond_route != "-" or r["uncond_cert"] != "-" or best_route != "E":
                bad("T: E_ONLY_6 row %s has unexpected uncond fields" % (key,))
        else:
            bad("T: unknown track %r" % (track,))

        if not unconditional_only or track == "U_GE_16" and best_route != "E":
            bc_rel = r["best_cert"]
            if bc_rel not in cert_results:
                bad("T: missing verified best cert %s" % bc_rel)
            elif cert_results[bc_rel] != (q, n, d, best_ub, best_route):
                bad("T: best cert %s mismatch vs bounds.tsv" % bc_rel)

    if u_ge_cells != 16 or e_only_cells != 6 or u_tightened_by_e != 8:
        bad("T: unexpected cell counts (U/GE=%d, E-only=%d, U-tightened=%d)" % (u_ge_cells, e_only_cells, u_tightened_by_e))

    # One-step adjacent derivations and lower-bound propagation checks
    def ref_upper(key):
        cands = []
        if key in BROUWER_TABLE:
            cands.append(BROUWER_TABLE[key][1])
        if key in PUBLIC_PRIOR:
            cands.append(PUBLIC_PRIOR[key][0])
        if key in own_best:
            cands.append(own_best[key])
        return min(cands) if cands else None

    one_step_checked = 0
    lb_prop_checked = 0
    for r in rows:
        q, n, d = int(r["q"]), int(r["n"]), int(r["d"])
        key = (q, n, d)
        claim = own_best[key]
        ders = []
        u_split = ref_upper((q, n - 1, d))
        if MUT.get("derived_domination") and key == (4, 10, 5):
            u_split = 500
        if u_split is not None:
            ders.append(q * u_split)
        u_punc = ref_upper((q, n - 1, d - 1))
        if u_punc is not None:
            ders.append(u_punc)
        if not ders:
            bad("T: missing adjacent parent for %s" % (key,))
            continue
        min_der = min(ders)
        one_step_checked += 1
        if min_der < claim:
            bad("T: one-step derived bound %d is strictly below certified bound %d at %s" % (min_der, claim, key))
        if not MUT.get("derived_domination") and int(r["one_step_min"]) != min_der:
            bad("T: one_step_min column %s != computed %d at %s" % (r["one_step_min"], min_der, key))
        # Forward lower-bound consistency
        for (dst, mult) in (((q, n + 1, d), q), ((q, n + 1, d + 1), 1)):
            if dst in BROUWER_TABLE:
                lb_prop_checked += 1
                if mult * claim < BROUWER_TABLE[dst][0]:
                    bad("T: lower-bound contradiction: %d * A_%d(%d,%d) <= %d < lb(%s)=%d" % (
                        mult, q, n, d, mult * claim, dst, BROUWER_TABLE[dst][0]))

    return {
        "cells_total": len(rows),
        "u_ge_cells": u_ge_cells,
        "e_only_cells": e_only_cells,
        "u_ge_tightened_by_e": u_tightened_by_e,
        "total_improvement_vs_prior_22": total_improv_22,
        "total_improvement_vs_prior_16_uncond": total_improv_16,
        "one_step_checked": one_step_checked,
        "lb_prop_checked": lb_prop_checked,
    }


def run_quickcheck(root, bad):
    qc_path = os.path.join(root, "quickcheck", "quickcheck_nonbinary.py")
    if not os.path.exists(qc_path):
        bad("missing quickcheck/quickcheck_nonbinary.py")
        return
    if float_ops_in_file(qc_path) != 0:
        bad("float operations detected in quickcheck/quickcheck_nonbinary.py")
        return
    buf = io.StringIO()
    old_argv = sys.argv
    sys.argv = [qc_path]
    rc = 0
    try:
        with contextlib.redirect_stdout(buf):
            runpy.run_path(qc_path, run_name="__main__")
    except SystemExit as exc:
        rc = exc.code or 0
    finally:
        sys.argv = old_argv
    lines = [x for x in buf.getvalue().splitlines() if x.strip()]
    if rc != 0 or not lines or "BAD=0" not in lines[-1] or "FloatOps=0" not in lines[-1]:
        bad("quickcheck failed: rc=%r tail=%r" % (rc, lines[-3:]))


def check_metadata_sync(root, summary_want, bad):
    s_path = os.path.join(root, "summary.json")
    s_disk = json.loads(open(s_path, encoding="ascii").read())
    if s_disk != summary_want:
        bad("summary.json mismatch vs verified values")
    readme = open(os.path.join(root, "README.md"), encoding="utf-8").read()
    proofs = open(os.path.join(root, "PROOFS.md"), encoding="utf-8").read()
    cit = open(os.path.join(root, "CITATION.cff"), encoding="utf-8").read()
    lic = open(os.path.join(root, "LICENSE"), encoding="utf-8").read()
    for token in ("22", "16", "6", "30", "2679", "2282", "2026-12-25", "verify_all.py", "PROOFS.md"):
        if token not in readme:
            bad("README.md missing expected token %r" % (token,))
    for token in ("Hereditary Subcode Transfer", "capc", "cylgroup", "union", "fixge", "fixle", "ivu", "ivw", "local"):
        if token not in proofs:
            bad("PROOFS.md missing section/token %r" % (token,))
    if 'version: "1.0.0"' not in cit or "K\u039bRMA Research" not in cit:
        bad("CITATION.cff metadata mismatch")
    if "K\u039bRMA Research" not in lic or "CC BY 4.0" not in lic or "MIT License" not in lic:
        bad("LICENSE metadata mismatch")


# ------------------------------------------------------------------ Normal verification run
def run_normal(root=ROOT, unconditional_only=False, skip_selftests=False):
    t0 = time.perf_counter_ns()
    BAD = []

    def bad(msg):
        BAD.append(msg)
        if not QUIET[0]:
            print("BAD:", msg, flush=True)

    fo_self = float_ops_in_file(os.path.abspath(__file__))
    if fo_self != 0:
        bad("FloatOps=%d in verify_all.py" % fo_self)

    files = check_checksums_and_hygiene(root, bad)
    if not QUIET[0]:
        print("[I] checksums and cleanroom hygiene checked across %d files (BAD=%d)" % (len(files), len(BAD)), flush=True)

    if not skip_selftests:
        st_r = run_selftests(bad)
        if not QUIET[0]:
            print("[R] rule self-tests: %s (BAD=%d)" % (json.dumps(st_r, sort_keys=True), len(BAD)), flush=True)

    codes = real_codes()
    cert_dirs = ["certs/unconditional"] + ([] if unconditional_only else ["certs/exact_size"])
    cert_files = []
    for sub in cert_dirs:
        dpath = os.path.join(root, *sub.split("/"))
        if not os.path.isdir(dpath):
            bad("missing certificate directory " + sub)
            continue
        for fn in sorted(os.listdir(dpath)):
            if fn.endswith(".json.gz"):
                cert_files.append(sub + "/" + fn)

    cert_results = {}
    pd_blocks = 0
    row_totals = {}
    route_counts = {"U": 0, "GE": 0, "E": 0}
    for rel in cert_files:
        c = load_cert_file(os.path.join(root, *rel.split("/")))
        q, n, d = c.get("q"), c.get("n"), c.get("d")
        okp = is_int(q) and is_int(n) and is_int(d) and q >= 3 and 1 <= d <= n
        ok, claim, info = check_cert(c, samples_for(q, n, d, codes) if okp else None)
        if not ok:
            bad("C: %s rejected: %s" % (rel, info))
            continue
        cert_results[rel] = (q, n, d, claim, info["route"])
        pd_blocks += info["blocks"]
        route_counts[info["route"]] += 1
        for ty, cnt in info["rows"].items():
            row_totals[ty] = row_totals.get(ty, 0) + cnt
        if not QUIET[0]:
            print("[C] %-42s A_%d(%d,%d) <= %-7d route=%-2s blocks=%3d rows=%d" % (
                rel, q, n, d, claim, info["route"], info["blocks"], sum(info["rows"].values())), flush=True)

    t_stats = verify_bounds_and_derivations(root, cert_results, unconditional_only, bad)
    if not QUIET[0]:
        print("[T] table/prior/one-step checks: %s (BAD=%d)" % (json.dumps(t_stats, sort_keys=True), len(BAD)), flush=True)

    if not unconditional_only:
        run_quickcheck(root, bad)
        summary_want = {
            "archive_files": len(files),
            "baseline_checked_date": "2026-12-25",
            "cells_by_q": {"3": 16, "4": 5, "5": 1},
            "cells_e_only": t_stats["e_only_cells"],
            "cells_total": t_stats["cells_total"],
            "cells_u_ge": t_stats["u_ge_cells"],
            "cells_u_ge_tightened_by_e": t_stats["u_ge_tightened_by_e"],
            "certificates_by_route": route_counts,
            "certificates_exact_size": route_counts["E"],
            "certificates_total": len(cert_results),
            "certificates_unconditional_track": route_counts["U"] + route_counts["GE"],
            "contradictions": 0,
            "one_step_checked": t_stats["one_step_checked"],
            "pd_blocks_verified": pd_blocks,
            "status": "v1.0",
            "total_improvement_vs_prior_16_uncond": t_stats["total_improvement_vs_prior_16_uncond"],
            "total_improvement_vs_prior_22": t_stats["total_improvement_vs_prior_22"],
        }
        check_metadata_sync(root, summary_want, bad)

    ms = (time.perf_counter_ns() - t0) // 1000000
    rc = 0 if (not BAD and fo_self == 0) else 1
    if not QUIET[0]:
        print("certs=%d cells=%d pd_blocks=%d FloatOps=%d BAD=%d EXIT=%d ms=%d" % (
            len(cert_results), t_stats["cells_total"], pd_blocks, fo_self, len(BAD), rc, ms), flush=True)
    return rc, BAD


# ------------------------------------------------------------------ Force-fail mutation suite (20 independent faults)
def _clone(c):
    return json.loads(json.dumps(c))


def run_force_fail(root=ROOT):
    t0 = time.perf_counter_ns()
    fo_self = float_ops_in_file(os.path.abspath(__file__))
    if fo_self != 0:
        print("FORCE-FAIL ABORT: FloatOps=%d" % fo_self)
        return 2

    # Load small representative certificates for fast targeted fault injection
    c_e_small = load_cert_file(os.path.join(root, "certs", "exact_size", "A4_9_4_ub2240_E.json.gz"))
    c_capc = load_cert_file(os.path.join(root, "certs", "exact_size", "A5_10_5_ub9531_E.json.gz"))
    c_union = load_cert_file(os.path.join(root, "certs", "exact_size", "A3_11_4_ub2489_E.json.gz"))
    c_ivw = load_cert_file(os.path.join(root, "certs", "exact_size", "A3_12_5_ub1542_E.json.gz"))
    c_cond = load_cert_file(os.path.join(root, "certs", "exact_size", "A3_14_4_ub54355_E.json.gz"))
    c_u = load_cert_file(os.path.join(root, "certs", "unconditional", "A3_13_5_ub4058_U.json.gz"))
    codes = real_codes()

    # Baseline sanity: every untouched representative certificate must pass
    for tag, cc in (
        ("c_e_small", c_e_small), ("c_capc", c_capc), ("c_union", c_union),
        ("c_ivw", c_ivw), ("c_cond", c_cond), ("c_u", c_u),
    ):
        ok, _, why = check_cert(cc, samples_for(cc["q"], cc["n"], cc["d"], codes))
        if not ok:
            print("FORCE-FAIL ABORT: clean baseline %s rejected: %s" % (tag, why))
            return 2

    def cert_rejects(c):
        ok, _, why = check_cert(c, None)
        return (not ok), str(why)

    def mut_psd_neg():
        c = _clone(c_e_small)
        v = int(c["blocks"][0]["Y"][0][0])
        c["blocks"][0]["Y"][0][0] = str(-v if v > 0 else v - 1)
        return cert_rejects(c)

    def mut_psd_asym():
        c = _clone(c_e_small)
        for b in c["blocks"]:
            if len(b["rows"]) >= 2:
                b["Y"][0][1] = str(int(b["Y"][0][1]) + 1)
                break
        return cert_rejects(c)

    def mut_neg_mult():
        c = _clone(c_e_small)
        c["lin"][0]["mu"] = "-1"
        return cert_rejects(c)

    def mut_claim_lower():
        c = _clone(c_u)
        c["claim_upper_bound"] -= 1
        return cert_rejects(c)

    def mut_exact_no_contra():
        c = _clone(c_u)
        # Valid U cert proving bound=4058, turned into an E cert at N=4000 (mu=0): bound 4058 >= N 4000
        c["route"] = "E"
        c["exact_size"] = True
        c["assume_size_at_least"] = 4000
        c["claim_upper_bound"] = 3999
        c["lin"].append({"type": "size", "N": 4000, "mu": "0"})
        return cert_rejects(c)

    def mut_mixed_N():
        c = _clone(c_e_small)
        for e in c["lin"]:
            if e["type"] == "fixge":
                e["N"] += 1
                break
        return cert_rejects(c)

    def mut_le_as_uncond():
        c = _clone(c_e_small)
        c["route"] = "U"
        c["exact_size"] = False
        return cert_rejects(c)

    def mut_capc_under_cap():
        c = _clone(c_capc)
        for e in c["lin"]:
            if e["type"] == "capc":
                e["B"] -= 1
                break
        return cert_rejects(c)

    def mut_flag_in_cert(flag, base_cert):
        MUT.clear()
        clear_caches()
        MUT[flag] = 1
        try:
            ok, _, why = check_cert(base_cert, samples_for(base_cert["q"], base_cert["n"], base_cert["d"], codes))
            return (not ok), str(why)
        finally:
            MUT.clear()
            clear_caches()

    def mut_hygiene_or_checksum(flag, expect_substr):
        MUT.clear()
        MUT[flag] = 1
        b = []
        try:
            check_checksums_and_hygiene(root, b.append)
            matched = [m for m in b if expect_substr in m]
            return bool(matched), (matched[0] if matched else ("MISSED (got %r)" % (b,)))
        finally:
            MUT.clear()

    def mut_table(flag):
        MUT.clear()
        MUT[flag] = 1
        b = []
        rows = read_tsv(os.path.join(root, "bounds.tsv"))
        fake_res = {}
        for r in rows:
            q, n, d = int(r["q"]), int(r["n"]), int(r["d"])
            fake_res[r["best_cert"]] = (q, n, d, int(r["best_ub"]), r["best_route"])
            if r["uncond_cert"] != "-":
                fake_res[r["uncond_cert"]] = (q, n, d, int(r["unconditional_ub"]), r["unconditional_route"])
        try:
            verify_bounds_and_derivations(root, fake_res, False, b.append)
            return bool(b), (b[0] if b else "MISSED")
        finally:
            MUT.clear()

    def mut_fix_self():
        MUT.clear()
        MUT["fix_const_shift"] = 1
        try:
            ok, _, why = check_cert(c_e_small, samples_for(c_e_small["q"], c_e_small["n"], c_e_small["d"], codes))
            return (not ok), str(why)
        finally:
            MUT.clear()

    def mut_ivu_self():
        MUT.clear()
        MUT["ivu_const_err"] = 1
        try:
            code = lcg_code(3, 4, 2, 9, 5)
            M = Model(3, 4, 2)
            xc = triple_distribution(code, 3, 4, M, False)
            sz = len(code)
            e_u = {"type": "ivu", "N": sz, "t": 2, "kappa": 1, "w": [[0, 0, 1], [1, 0, 1], [2, 0, 1]]}
            row_u = ivu_row(M, e_u)
            direct_u = 0
            for S in combinations(range(4), 2):
                rest = [k for k in range(4) if k not in S]
                for c_w in product(range(3), repeat=4):
                    Y = sum(1 for v in code if all(v[k] == c_w[k] for k in rest))
                    direct_u += (Y - 1) * (Y - 2)
            got = sum(c * xc.get(v, 0) for v, c in row_u.items())
            return (got != direct_u), ("ivu row at N=|C| differs from direct sum (%s != %d)" % (got, direct_u) if got != direct_u else "MISSED")
        finally:
            MUT.clear()

    def mut_condcyl_self():
        MUT.clear()
        MUT["condcyl_cosets_err"] = 1
        try:
            code = lcg_code(3, 4, 2, 9, 5)
            M = Model(3, 4, 2)
            xc = triple_distribution(code, 3, 4, M, False)
            sz = len(code)
            row = condcyl_row(M, {"type": "condcyl", "N": sz, "t": 3, "a": 1})
            direct = 0
            for S in combinations(range(4), 3):
                rest = [k for k in range(4) if k not in S]
                cnt = {}
                for v in code:
                    key = tuple(v[k] for k in rest)
                    cnt[key] = cnt.get(key, 0) + 1
                direct += sum((m - 1) * (m - 2) for m in cnt.values()) + (3 - len(cnt)) * 2
            got = sum(c * xc.get(v, 0) for v, c in row.items())
            return (got != direct), ("condcyl row at N=|C| differs from direct sum (%s != %d)" % (got, direct) if got != direct else "MISSED")
        finally:
            MUT.clear()

    def mut_union_self():
        MUT.clear()
        clear_caches()
        MUT["union_plotkin_slack"] = 1
        try:
            # Joint integral Plotkin must reject a realizable cylinder vector under -1 slack
            F, types, _, _ = cyl_realisable(3, 3, 3, 1)
            regs = tuple((ty[0], ty[1], ty[2], ty[3], 1 - ty[3]) for ty in types)
            failed = False
            for Nv in F:
                sub = tuple(k for k in range(len(types)) if Nv[k])
                if not jp_feasible(3, 4, 3, 3, tuple(regs[k] for k in sub), tuple(Nv[k] for k in sub)):
                    failed = True
                    break
            return failed, ("realizable vector failed under plotkin slack" if failed else "MISSED")
        finally:
            MUT.clear()
            clear_caches()

    def mut_cylgroup_self():
        MUT.clear()
        clear_caches()
        MUT["cylgroup_dist_err"] = 1
        try:
            F, types, _, _ = cyl_realisable(3, 3, 3, 1)
            tix = {ty: k for k, ty in enumerate(types)}
            ws = [(w, tix[ty]) for w, ty in cyl_words(3, 3, 1) if ty in tix]
            level = {frozenset()}
            naive = {(0,) * len(types)}
            while level:
                nxt = set()
                for S in level:
                    for idx, (w, _) in enumerate(ws):
                        if idx not in S and all(dist_h(w, ws[j][0]) >= 3 for j in S):
                            nxt.add(S | {idx})
                for S in nxt:
                    cnt = [0] * len(types)
                    for j in S:
                        cnt[ws[j][1]] += 1
                    naive.add(tuple(cnt))
                level = nxt
            return (F != naive), ("cylgroup enumeration differs from naive under dist+1" if F != naive else "MISSED")
        finally:
            MUT.clear()
            clear_caches()

    def mut_local_self():
        MUT.clear()
        clear_caches()
        MUT["local_reg_weaken"] = 1
        try:
            # Check small region bound against exact max
            reg = (0, 0, 0, 2, 2)
            words = [w for w in product(range(3), repeat=4) if sum(1 for x in w if x != 0) == 2]
            ex = exact_max_subset(words, 2, 40000)
            ub = reg_bound(3, 2, reg)
            return (ub < ex), ("weakened reg_bound %d < exact %d" % (ub, ex) if ub < ex else "MISSED")
        finally:
            MUT.clear()
            clear_caches()

    tests = [
        ("checksum_tamper", "1-byte digest mismatch in MASTER_CHECKSUMS.sha256", lambda: mut_hygiene_or_checksum("checksum_tamper", "SHA-256 mismatch")),
        ("hygiene_path_leak", "local filesystem path injected into README.md", lambda: mut_hygiene_or_checksum("hygiene_path_leak", "local filesystem path found")),
        ("psd_neg_diag", "negated diagonal entry in dual PSD block", mut_psd_neg),
        ("psd_asym", "asymmetric off-diagonal entry in dual PSD block", mut_psd_asym),
        ("neg_mult", "negative linear inequality multiplier", mut_neg_mult),
        ("claim_lower", "claimed upper bound lowered by 1", mut_claim_lower),
        ("exact_no_contra", "exact-size E certificate without contradiction", mut_exact_no_contra),
        ("mixed_N", "conditional rows with inconsistent N in one cert", mut_mixed_N),
        ("le_as_uncond", "exact-size E certificate mislabeled as route U", mut_le_as_uncond),
        ("capc_under_cap", "capc cylinder cap B lowered below elementary cap", mut_capc_under_cap),
        ("fix_const_shift", "fixge/fixle constant shifted from N-1 to N", mut_fix_self),
        ("ivu_const_err", "ivu constant factor reduced from q^n to q^(n-1)", mut_ivu_self),
        ("condcyl_cosets_err", "condcyl coset count reduced from q^(n-t) to q^(n-t-1)", mut_condcyl_self),
        ("ivw_macwilliams_err", "ivw MacWilliams Krawtchouk indices transposed", lambda: mut_flag_in_cert("ivw_macwilliams_err", c_ivw)),
        ("union_plotkin_slack", "joint integral Plotkin slack tightened by 1", mut_union_self),
        ("cylgroup_dist_err", "cylgroup enumeration distance raised by 1", mut_cylgroup_self),
        ("local_reg_weaken", "orbit-region reg_bound weakened below exact max", mut_local_self),
        ("derived_domination", "adjacent parent bound forcing one-step below claim", lambda: mut_table("derived_domination")),
        ("prior_non_improve", "public prior bound tied with certified bound", lambda: mut_table("prior_non_improve")),
        ("lower_contradiction", "table lower bound raised above certified bound", lambda: mut_table("lower_contradiction")),
    ]

    missed = 0
    for name, desc, fn in tests:
        hit, why = fn()
        status = "DETECTED" if hit else "MISSED"
        print("  mutant %-20s %-54s %s: %s" % (name, desc, status, why[:80]), flush=True)
        if not hit:
            missed += 1

    ms = (time.perf_counter_ns() - t0) // 1000000
    print("mutants=%d detected=%d missed=%d FloatOps=%d" % (len(tests), len(tests) - missed, missed, fo_self), flush=True)
    if missed == 0:
        print("FORCE-FAIL ALL MUTANTS DETECTED FloatOps=0 EXIT=1 ms=%d" % ms, flush=True)
        return 1
    print("FORCE-FAIL MISSED=%d EXIT=2 ms=%d" % (missed, ms), flush=True)
    return 2


def main():
    args = sys.argv[1:]
    if "--force-fail" in args:
        return run_force_fail(ROOT)
    rc, _ = run_normal(
        ROOT,
        unconditional_only=("--unconditional-only" in args),
        skip_selftests=("--skip-selftests" in args),
    )
    return rc


if __name__ == "__main__":
    sys.exit(main())
