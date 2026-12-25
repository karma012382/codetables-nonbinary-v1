# Improved upper bounds for general nonbinary codes A_q(n, d) (q = 3, 4, 5): exact certificates and verification

Status: **v1.0** (public baseline checked **2026-12-25**)

This cleanroom verification archive provides **22** strictly improved upper bounds on the maximum size $A_q(n, d)$ of general (unrestricted, not necessarily linear) $q$-ary error-correcting codes over alphabets of size $q \in \{3, 4, 5\}$, certified by **30** exact-integer three-point Terwilliger semidefinite programming dual certificates (**3614** positive definite dual blocks in total) and verified with zero floating-point arithmetic (`FloatOps = 0`) using only Python's standard library.

## Scope and Proof-Route Separation

Every certified upper bound in this archive strictly improves both Brouwer's online tables for general $q$-ary codes (`ternary-1.html`, `quaternary-1.html`, `5ary-1.html`, checked 2026-12-25) and the tightest known public preprints/datasets checked as of 2026-12-25 (Hashimoto, Zenodo 24912280, 2026-12-07; Vander Galien v1.0/v1.1/v1.6/v1.7/v1.8, Zenodo 25161090/25164848/25178234/25180047/25506338, 2026-12-13 to 2026-12-21; Correia v1.0/v2.0, Zenodo 25258395 and 25260744, 2026-12-16). Priority claim: as of the public baseline check on 2026-12-25 (Brouwer's tables for general q-ary codes; Hashimoto, Zenodo 24912280; Vander Galien v1.0-v1.8, Zenodo 25161090-25506338; Correia v1.0/v2.0, Zenodo 25258395/25260744; arXiv), each of the 22 bounds is strictly below every published upper bound for its cell, and to our knowledge these bounds are published here for the first time. Released by KΛRMA Research. First public release: 25 December 2026 (UTC), [doi:10.5281/zenodo.25627414](https://doi.org/10.5281/zenodo.25627414).

To make the logical dependencies completely transparent, the **22** cells and **30** certificates are explicitly separated into two tracks:

| Track | Cells | Certificates | Proof route | Subcode step required? | Total improvement vs. 2026-12-25 prior |
|---|---:|---:|---|---|---:|
| **Track 1 (`certs/unconditional/`)** | **16** | **16** (15 `U` + 1 `GE`) | Unconditional (`U`) or lower-size conditional (`GE`) | **No** | **2282** codewords (16 cells) |
| **Track 2 (`certs/exact_size/`)** | **6** new + **8** tightened | **14** (`E`) | Exact-size contradiction (`E`) via Hereditary Subcode Transfer | **Yes** (deleting words from any code of size $\ge N$ yields a code of size $N$) | **2679** codewords across all **22** cells |

Complete, self-contained mathematical proofs for all 16 canonical linear inequality families (`parent`, `local`, `anticode`, `union`, `cylgroup`, `intvar`, `intvar2`, `ivx`, `intvar3`, `condcyl`, `ivu`, `ivw`, `fixge`, `capc`, `size`, `fixle`), all five elementary `capc` cylinder caps, and the Hereditary Subcode Transfer Theorem are given in [`PROOFS.md`](PROOFS.md).

## Track 1: 16 Cells Strictly Improved Without Subcode Transfer (`certs/unconditional/`)

All 16 cells below strictly beat the 2026-12-25 public upper bound using only `U` (15 cells) or `GE` (1 cell, $A_3(15, 5)$) certificates with no upper-size constraint (`LE` rows = 0). Eight of these 16 cells are further tightened by exact-size (`E`) certificates in `certs/exact_size/`.

| Cell | Brouwer [lb, ub] | 2026-12-25 Prior UB | Unconditional / GE UB | Best Certified UB | Delta vs. Prior | Prior Source |
|---|---|---|---|---|---:|---|
| A_3(11,4) | [1458, 2561] | 2524 | **2516** (U) | **2489** (E, N=2490) | -35 | Hashimoto (Zenodo 24912280, 2026-12-07) |
| A_3(13,5) | [2187, 4078] | 4077 | **4058** (U) | **4058** (U) | -19 | VanderGalien v1.0 (Zenodo 25161090, 2026-12-13) |
| A_3(14,4) | [27702, 54774] | 54730 | **54508** (U) | **54355** (E, N=54356) | -375 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(14,5) | [6561, 10624] | 10557 | **10468** (U) | **10468** (U) | -89 | Hashimoto (Zenodo 24912280, 2026-12-07) |
| A_3(14,6) | [2187, 3660] | 3659 | **3642** (U) | **3642** (U) | -17 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(15,4) | [83106, 149585] | 148279 | **147727** (U) | **147683** (E, N=147684) | -596 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(15,5) | [10206, 29213] | 29142 | **28951** (GE) | **28951** (GE) | -191 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(15,6) | [3321, 9904] | 9885 | **9852** (U) | **9836** (E, N=9837) | -49 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(15,7) | [729, 2204] | 2201 | **2198** (U) | **2198** (U) | -3 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(16,4) | [216513, 424001] | 423974 | **423174** (U) | **423174** (U) | -800 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(16,5) | [19683, 77217] | 77196 | **77067** (U) | **77067** (U) | -129 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(16,6) | [6561, 27356] | 27293 | **27216** (U) | **27176** (E, N=27177) | -117 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(16,7) | [1458, 6235] | 6228 | **6205** (U) | **6205** (U) | -23 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(16,8) | [486, 1923] | 1913 | **1906** (U) | **1898** (E, N=1899) | -15 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_4(10,5) | [1024, 2045] | 2043 | **2018** (U) | **2015** (E, N=2016) | -28 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_4(11,6) | [1024, 1780] | 1754 | **1667** (U) | **1653** (E, N=1654) | -101 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |

## Track 2: 6 Additional Cells Strictly Improved via Exact-Size Contradiction (`certs/exact_size/`)

Each of the 6 cells below excludes the existence of any distance-$\ge d$ code of exact size $N$ (combining `H`, `GE`, and `LE` rows at the single size $N$ to obtain dual bound $< N$), which by hereditariness of unrestricted codes implies $A_q(n, d) \le N - 1$.

| Cell | Brouwer [lb, ub] | 2026-12-25 Prior UB | Best Certified UB | Delta vs. Prior | One-Step Min | Prior Source |
|---|---|---|---:|---:|---:|---|
| A_3(12,5) | [729, 1557] | 1545 | **1542** (E, N=1543) | -3 | 2187 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_3(13,4) | [13122, 19270] | 19092 | **19026** (E, N=19027) | -66 | 19683 | VanderGalien v1.1 (Zenodo 25164848, 2026-12-13) |
| A_4(9,4) | [1152, 2314] | 2245 | **2240** (E, N=2241) | -5 | 2252 | VanderGalien v1.0 (Zenodo 25161090, 2026-12-13) |
| A_4(10,4) | [4192, 8951] | 8830 | **8826** (E, N=8827) | -4 | 8960 | VanderGalien v1.0 (Zenodo 25161090, 2026-12-13) |
| A_4(12,6) | [4096, 5864] | 5825 | **5814** (E, N=5815) | -11 | 6225 | VanderGalien v1.0 (Zenodo 25161090, 2026-12-13) |
| A_5(10,5) | [3125, 9559] | 9534 | **9531** (E, N=9532) | -3 | 9591 | VanderGalien v1.0 (Zenodo 25161090, 2026-12-13) |

## Verify Everything (One Command, Python Standard Library Only)

Run from the root of this release directory:

```bash
python3 -I -B -X utf8 verify_all.py
```

The final line must report `FloatOps=0 BAD=0 EXIT=0`. In a single standalone pass (typically under one minute on a single CPU core), `verify_all.py`:
1. Verifies `MASTER_CHECKSUMS.sha256` for every file, checks cleanroom ASCII/UTF-8 hygiene and zero local paths, and AST-scans itself and `quickcheck/quickcheck_nonbinary.py` for `FloatOps = 0`.
2. Runs first-principles mathematical rule self-tests (Terwilliger block-diagonalization homomorphism check, exhaustive orbit-region and anticode checks, joint integral Plotkin and naive cylinder enumeration cross-checks, direct integer sums for every integer-variance / occupancy / triple-level size / capped cubic row on real codes, nested subcode sign-range checks, hereditary code-size enumeration on $\mathbb{F}_2^4$, and reproduction of all 5 elementary `capc` cylinder caps).
3. Verifies all **30** certificates in exact integer arithmetic (strict JSON schema whitelist, Bareiss positive definiteness of all **3614** dual blocks, first-principles re-derivation of every linear row, exact rational bound and route rules, and real-code substitution identities).
4. Confirms strict improvement over Brouwer's tables and 2026-12-25 public priors, zero domination by one-step split/puncture derivations (`q * A_q(n-1, d)` and `A_q(n-1, d-1)`), and zero lower-bound contradictions (`contradictions = 0`).
5. Executes `quickcheck/quickcheck_nonbinary.py` and checks metadata synchronization across `bounds.tsv`, `summary.json`, `README.md`, `PROOFS.md`, `CITATION.cff`, and `LICENSE`.

### Optional Verification Modes

Verify only the 16 subcode-free (`U`/`GE`) cells. Full verification of all 22 cells requires the default run (`verify_all.py`).

```bash
python3 -I -B -X utf8 verify_all.py --unconditional-only
```

Run the 20-mutant negative-control suite (checksum tamper, negative PSD diagonal, asymmetric block, negative multiplier, lowered claim, exact-size without contradiction, mixed $N$, route mismatch, `capc` cap violation, row-formula perturbations, derived-bound domination, tie with prior, lower-bound contradiction, path-hygiene leak; must exit with `EXIT=1`):

```bash
python3 -I -B -X utf8 verify_all.py --force-fail
```

### Quick Check (a few seconds)

Verify 7 representative certificates spanning $q \in \{3, 4, 5\}$, all three routes (`U`, `GE`, `E`), and every primary inequality family:

```bash
python3 -I -B -X utf8 quickcheck/quickcheck_nonbinary.py
python3 -I -B -X utf8 quickcheck/quickcheck_nonbinary.py --force-fail
```

## Archive Layout

- `README.md`: overview, tables, and verification commands
- `PROOFS.md`: complete self-contained soundness proofs for all 16 canonical row families, the 5 `capc` elementary caps, and the Hereditary Subcode Transfer Theorem
- `bounds.tsv`: machine-readable table of all 22 certified cells (both tracks, priors, one-step derived minima, certificate paths)
- `summary.json`: machine-readable summary counts
- `verify_all.py`: standalone zero-float (`FloatOps = 0`) verifier and 20-mutant `--force-fail` suite
- `certs/unconditional/`: 16 canonical gzip-compressed exact-integer dual certificates (15 `U` + 1 `GE`)
- `certs/exact_size/`: 14 canonical gzip-compressed exact-integer dual certificates (6 `E`-only cells + 8 `E` tightenings of Track 1 cells)
- `quickcheck/quickcheck_nonbinary.py`: fast representative certificate check (7 certificates, all 3 routes)
- `CITATION.cff`: citation metadata (CFF 1.2.0)
- `LICENSE`: dual license (CC BY 4.0 for data and proofs; MIT License for `*.py` verification code)
- `MASTER_CHECKSUMS.sha256`: SHA-256 digests of every file in the release

## Citation and License

See [`CITATION.cff`](CITATION.cff) (version `1.0.0`, author `KΛRMA Research`). Data and proof documents: CC BY 4.0. Verification code (`*.py`): MIT License (see [`LICENSE`](LICENSE)).
