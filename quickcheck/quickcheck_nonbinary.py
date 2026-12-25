#!/usr/bin/env python3
"""quickcheck_nonbinary.py -- fast exact-integer check of 7 representative certificates.

Pure Python 3 standard library only. Exact integer and Fraction arithmetic only (FloatOps = 0).
Covers all three alphabets (q = 3, 4, 5), all three proof routes (U, GE, E), and all primary inequality
families (local, parent, anticode, union, cylgroup, intvar, ivx, intvar3, condcyl, ivu, ivw, capc, fixge,
fixle, size).

Usage:
  python -I -B -X utf8 quickcheck/quickcheck_nonbinary.py               (expect BAD=0 FloatOps=0 EXIT=0)
  python -I -B -X utf8 quickcheck/quickcheck_nonbinary.py --force-fail  (expect DETECTED FloatOps=0 EXIT=1)
"""
import ast
import hashlib
import json
import os
import sys
import time

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import verify_all as va  # noqa: E402

CASES = (
    ("certs/unconditional/A3_13_5_ub4058_U.json.gz", 3, 13, 5, 4058, "U"),
    ("certs/unconditional/A3_15_5_ub28951_GE.json.gz", 3, 15, 5, 28951, "GE"),
    ("certs/exact_size/A3_11_4_ub2489_E.json.gz", 3, 11, 4, 2489, "E"),
    ("certs/exact_size/A3_12_5_ub1542_E.json.gz", 3, 12, 5, 1542, "E"),
    ("certs/exact_size/A4_9_4_ub2240_E.json.gz", 4, 9, 4, 2240, "E"),
    ("certs/exact_size/A4_10_4_ub8826_E.json.gz", 4, 10, 4, 8826, "E"),
    ("certs/exact_size/A5_10_5_ub9531_E.json.gz", 5, 10, 5, 9531, "E"),
)


def float_ops_self():
    src = open(os.path.abspath(__file__), encoding="ascii").read()
    n = 0
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n += 1
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            n += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            n += 1
    return n


def load_checksums():
    out = {}
    p = os.path.join(ROOT, "MASTER_CHECKSUMS.sha256")
    for ln in open(p, encoding="ascii").read().splitlines():
        if ln.strip():
            h, rel = ln.split("  ", 1)
            out[rel] = h
    return out


def main():
    t0 = time.perf_counter_ns()
    fo = float_ops_self() + va.float_ops_in_file(os.path.join(ROOT, "verify_all.py"))
    if fo != 0:
        print("BAD: FloatOps=%d" % fo)
        return 2
    force_fail = "--force-fail" in sys.argv[1:]
    sums = load_checksums()
    codes = va.real_codes()

    if force_fail:
        rel, q, n, d, want, route = CASES[3]
        c = va.load_cert_file(os.path.join(ROOT, *rel.split("/")))
        v = int(c["blocks"][0]["Y"][0][0])
        c["blocks"][0]["Y"][0][0] = str(-v if v > 0 else v - 1)
        ok, _, why = va.check_cert(c, None)
        if not ok:
            print("FORCE-FAIL DETECTED (%s): %s | FloatOps=0 EXIT=1" % (rel, why))
            return 1
        print("FORCE-FAIL MISSED EXIT=2")
        return 2

    bad = 0
    for (rel, q, n, d, want, route) in CASES:
        fp = os.path.join(ROOT, *rel.split("/"))
        h = hashlib.sha256(open(fp, "rb").read()).hexdigest()
        if sums.get(rel) != h:
            bad += 1
            print("BAD checksum mismatch:", rel)
            continue
        c = va.load_cert_file(fp)
        ok, claim, info = va.check_cert(c, va.samples_for(q, n, d, codes))
        if not ok or claim != want or info["route"] != route:
            bad += 1
            print("BAD %s: ok=%r claim=%r info=%r" % (rel, ok, claim, info))
            continue
        print("PASS A_%d(%d,%d) <= %d (route=%s, blocks=%d, rows=%s)" % (
            q, n, d, claim, route, info["blocks"], json.dumps(info["rows"], sort_keys=True)))
    ms = (time.perf_counter_ns() - t0) // 1000000
    rc = 0 if bad == 0 else 1
    print("quickcheck=%d FloatOps=0 BAD=%d EXIT=%d ms=%d" % (len(CASES), bad, rc, ms))
    return rc


if __name__ == "__main__":
    sys.exit(main())
