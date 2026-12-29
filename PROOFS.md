# Self-Contained Soundness Proofs for All Certificate Inequalities

This document gives complete, self-contained mathematical proofs of soundness for the three-point Terwilliger semidefinite programming formulation, every linear inequality family appearing in `certs/unconditional/` and `certs/exact_size/`, the five elementary cylinder caps used in cubic occupancy rows, and the hereditary subcode transfer theorem used for exact-size contradiction certificates.

Every algebraic identity and elementary bound below is independently verified in exact integer arithmetic (zero floating-point operations) by `verify_all.py`.

---

## 1. Definitions and Notation

Let $q \ge 3$ and $n \ge d \ge 1$ be integers, and let $Q = \{0, 1, \dots, q-1\}$.
A **(general / unrestricted) $q$-ary code** of length $n$ and minimum Hamming distance at least $d$ is any finite subset $C \subseteq Q^n$ satisfying

```math
\forall u, v \in C,\quad u \ne v \implies d_H(u, v) \ge d,
```

where $d_H(u, v) = |\{k \in \{1, \dots, n\} : u_k \ne v_k\}|$.
No linearity, additivity, symmetry, or inclusion-maximality is assumed.
We denote the maximum size of such a code by

```math
A_q(n, d) = \max \{ |C| : C \subseteq Q^n,\ \forall u \ne v \in C,\ d_H(u, v) \ge d \}.
```

### 1.1 Triple distribution variables

For any ordered triple $(u, v, w) \in (Q^n)^3$, let

```math
i = d_H(u, v),\qquad j = d_H(u, w),\qquad l = d_H(v, w),
```

and let $t = |\{k : u_k \ne v_k \text{ and } u_k \ne w_k\}|$ and $p = |\{k : v_k = w_k \ne u_k\}|$.
Then $l = i + j - t - p$, and $e = t - p$ is the number of coordinates where $u_k, v_k, w_k$ are pairwise distinct.

Two unordered triples $\{u, v, w\}$ lie in the same orbit under $\mathrm{Aut}(Q^n) = S_q \wr S_n$ if and only if they share the canonical class

```math
\mathrm{cls}(i, j, t, p) = (\mathrm{sort}(i, j, i+j-t-p),\ t - p).
```

For a fixed $u \in Q^n$, the number of ordered pairs $(v, w) \in (Q^n)^2$ with parameters $(i, j, t, p)$ is

```math
\gamma(q, n; i, j, t, p) = \frac{n!}{(n - i - j + t)!\,(i - t)!\,(j - t)!\,(t - p)!\,p!} (q - 1)^{i + j - t} (q - 2)^{t - p}.
```

For any non-empty code $C \subseteq Q^n$ of minimum distance at least $d$, define for each valid class $c$ (having pairwise distances $i, j, l \in \{0\} \cup \{d, \dots, n\}$): for any ordered representative $(i, j, t, p)$ of $c$,

```math
x_c = \frac{|\{(u, v, w) \in C^3 \text{ of ordered type } (i, j, t, p)\}|}{|C| \cdot \gamma(q, n; i, j, t, p)} \ge 0;
```

this value does not depend on the representative.
In particular:
- For the zero class $c_0 = (0, 0, 0, 0)$, $x_{c_0} = 1$.
- For each pair class $c_l = (0, l, l, 0)$ with $l \ge d$, letting $a_l = x_{c_l}$ and $A_l = \binom{n}{l}(q-1)^l a_l = \frac{1}{|C|}|\{(u, v) \in C^2 : d_H(u, v) = l\}|$, we have

```math
  |C| = 1 + \sum_{l=d}^{n} \binom{n}{l}(q - 1)^l a_l = \sum_{l \in \{0\} \cup [d, n]} c_{\mathrm{obj}}(l)\, a_l,
```

  where $c_{\mathrm{obj}}(l) = \binom{n}{l}(q - 1)^l$.

---

## 2. Three-Point Terwilliger Algebra PSD Blocks and Dual Bound Identity

Following Gijswijt, Schrijver, and Tanaka (2006), let $\mathcal{A}_q(n)$ be the Terwilliger algebra of the Hamming scheme $H(n, q)$. Its Wedderburn block diagonalization is indexed by integer pairs $(a, k)$ with $0 \le a \le k$ and $2k \le n + a$. For each $(a, k)$, the block has rows and columns indexed by $i, j \in \{k, k+1, \dots, n + a - k\}$.

Define the exact integer polynomial coefficients:

```math
\beta(m, t, i, j, k) = \sum_{u = t}^{m} (-1)^{u - t} \binom{u}{t}\binom{m - 2k}{m - k - u}\binom{m - k - u}{i - u}\binom{m - k - u}{j - u},
```

```math
g(q, a, t, p) = \sum_{g = 0}^{p} (-1)^{a - g}\binom{a}{g}\binom{t - a}{p - g}(q - 2)^{t - a - p + g},
```

```math
\alpha_{\mathbb{Z}}(q, n; i, j, t, p; a, k) = \beta(n - a, t - a, i - a, j - a, k - a)\, g(q, a, t, p)\,(q - 1)^{n - t}.
```

(For $t < a$, $\alpha_{\mathbb{Z}} = 0$.) This integer scaling differs from the standard matrix entries $\alpha(i,j,t,p;a,k)$ only by positive diagonal congruences $(q-1)^{n - (i+j)/2}$, which preserve symmetry and positive semidefiniteness.

For every code $C \subseteq Q^n$ with triple distribution $x$, the symmetric matrices

```math
(B_{a,k}(x))_{i,j} = \sum_{t,p} \alpha_{\mathbb{Z}}(q, n; i, j, t, p; a, k)\, x_{\mathrm{cls}(i, j, t, p)},
```

```math
(B'_{a,k}(x))_{i,j} = \sum_{t,p} \alpha_{\mathbb{Z}}(q, n; i, j, t, p; a, k)\,\bigl(x_{c_{i+j-t-p}} - x_{\mathrm{cls}(i, j, t, p)}\bigr)
```

are positive semidefinite (corresponding to the two-sided restriction of the indicator matrix of $C$ and its complement on $\mathcal{A}_q(n)$). Consequently, for any symmetric positive definite integer matrix $Y_{a,k}$ (or $Y'_{a,k}$) supported on a subset of rows of $(a, k)$,

```math
\langle Y_{a,k},\, B_{a,k}(x) \rangle \ge 0,\qquad \langle Y'_{a,k},\, B'_{a,k}(x) \rangle \ge 0.
```

**Certificate accumulation and $\theta$-absorption.**
Given $\Delta = 2^L$, positive definite integer matrices $Y_b$ (verified via Sylvester's criterion using exact fraction-free Bareiss elimination: all leading principal minors strictly positive), and non-negative integer multipliers $\mu_r \ge 0$ on valid linear inequalities $\mathrm{row}_r(x) \ge 0$, define the exact integer vector $\mathrm{coef}$ by

```math
\sum_{w} \mathrm{coef}[w]\, x_w = \Delta\, |C|(x) + \sum_{b} \langle Y_b,\, B_b(x) \rangle + \sum_{r} \mu_r\, \mathrm{row}_r(x).
```

Suppose every non-zero triple variable $w$ (not a pair variable and not $c_0$) satisfies $\mathrm{coef}[w] \le 0$. Since $x_w \ge 0$, we obtain

```math
\Delta\, |C| \le \mathrm{coef}[c_0] + \sum_{l = d}^{n} \mathrm{coef}[c_l]\, a_l.
```

Define the exact rational number

```math
\theta = \max\Bigl(0,\ \max_{l \ge d,\ \mathrm{coef}[c_l] > 0} \frac{\mathrm{coef}[c_l]}{\Delta\, c_{\mathrm{obj}}(l)}\Bigr).
```

If $\theta < 1$, then $\sum_{l \ge d} \mathrm{coef}[c_l]\, a_l \le \theta \Delta \sum_{l \ge d} c_{\mathrm{obj}}(l)\, a_l = \theta \Delta (|C| - 1)$, whence

```math
\Delta (1 - \theta)\, |C| \le \mathrm{coef}[c_0] - \theta \Delta \implies |C| \le \left\lfloor \frac{\mathrm{coef}[c_0] - \theta \Delta}{\Delta (1 - \theta)} \right\rfloor.
```

All arithmetic in this bound is exact rational integer arithmetic with $\theta = t_p / t_r$, $\mathrm{num} = \mathrm{coef}[c_0]\, t_r - t_p \Delta$, $\mathrm{den} = \Delta (t_r - t_p)$, and $\mathrm{bound} = \lfloor \mathrm{num} / \mathrm{den} \rfloor$.

---

## 3. Row Classes and the Hereditary Subcode Transfer Theorem

Every linear inequality $\mathrm{row}_r(x) \ge 0$ belongs to exactly one of three validity classes with respect to a target integer size $N \ge 1$:

| Class | Code domain | Hereditary behavior | Row types in this release |
|---|---|---|---|
| **H** (Unconditional) | All codes $C$ with $d(C) \ge d$ | Preserved by every subcode $C' \subseteq C$ | `parent`, `local`, `anticode`, `union`, `cylgroup`, `intvar`, `intvar2`, `ivx`, `intvar3` |
| **GE** (Lower-size conditional) | All codes $C$ with $d(C) \ge d$ and $|C| \ge N$ | Preserved for subcodes of size $\ge N$; not guaranteed below $N$ | `condcyl`, `ivu`, `ivw`, `fixge`, `capc` |
| **LE** (Upper-size conditional) | All codes $C$ with $d(C) \ge d$ and $|C| \le N$ | Preserved by every subcode; not valid for codes with $|C| > N$ | `size`, `fixle` |

### Theorem 3.1 (Unconditional route `U`)
If a valid certificate uses only **H** rows and yields integer floor `bound`, then $A_q(n, d) \le \mathrm{bound}$.

*Proof.* Every code $C$ with $d(C) \ge d$ satisfies all PSD blocks and all **H** rows, hence $|C| \le \mathrm{bound}$. $\square$

### Theorem 3.2 (Lower-size conditional route `GE` — no subcode step)
If a valid certificate uses only **H** and **GE** rows, all **GE** rows carry the same integer parameter $N \ge 1$, and the dual identity yields integer floor `bound`, then

```math
A_q(n, d) \le \max(N - 1,\ \mathrm{bound}).
```

*Proof.* Let $C \subseteq Q^n$ be any code with $d(C) \ge d$. Either $|C| \le N - 1$, or $|C| \ge N$. In the latter case, $C$ itself satisfies all **H** rows and all **GE** rows at parameter $N$, so $|C| \le \mathrm{bound}$. In both cases $|C| \le \max(N - 1, \mathrm{bound})$. No subcode selection is used. $\square$

### Theorem 3.3 (Exact-size contradiction route `E` — Hereditary Subcode Transfer)
Suppose a valid certificate uses **H**, **GE**, and at least one **LE** row, all **GE** and **LE** rows carry the same integer parameter $N \ge 1$, and the dual identity yields integer floor $\mathrm{bound} < N$. Then

```math
A_q(n, d) \le N - 1.
```

*Proof.*
1. **No code has exact size $N$:** Suppose for contradiction that $C' \subseteq Q^n$ is a code with $d(C') \ge d$ and $|C'| = N$. Because $|C'| \ge N$ and $|C'| \le N$ hold simultaneously, $x(C')$ satisfies every PSD block and every **H**, **GE**, and **LE** row of the certificate. By Section 2, $N = |C'| \le \mathrm{bound} < N$, a contradiction.
2. **Hereditary transfer:** The family of codes $\{C \subseteq Q^n : d(C) \ge d\}$ is *hereditary*: if $C$ has minimum distance $\ge d$ and $C' \subseteq C$, then any two distinct words of $C'$ lie in $C$ and therefore have distance $\ge d$. Hence if any code $C$ had $|C| \ge N$, deleting $|C| - N$ arbitrary codewords would yield a subcode $C' \subseteq C$ with $d(C') \ge d$ and $|C'| = N$, contradicting Step 1. Thus $|C| \le N - 1$ for every code $C$, i.e., $A_q(n, d) \le N - 1$. $\square$

*Remark (necessity of hereditariness and exact validity ranges).*
Hereditariness is strictly required: non-hereditary families such as additive codes or inclusion-maximal codes can have gaps in achievable sizes (e.g., in $\mathbb{F}_2^4$ with $d=2$, additive code sizes are $\{1, 2, 4, 8\}$ with a gap at $N=3$, and inclusion-maximal sizes are $\{4, 5, 8\}$). Likewise, no row valid only for maximal codes (such as sphere covering) may be placed in class **H**. Every **H** row proved below holds for arbitrary unrestricted codes, and every **GE** / **LE** row is proved for its exact size domain.

---

## 4. Soundness Proofs of Unconditional (**H**) Row Families

Fix any code $C \subseteq Q^n$ with $d(C) \ge d$.

### 4.1 Orbit-region rows: `parent` and `local`

Fix an ordered pair of codewords $(u, v) \in C^2$ at distance $D = d_H(u, v) \in \{0\} \cup [d, n]$. By coordinate permutation and symbol relabeling, assume $u = 0^n$ and $v = 1^D 0^{n-D}$. For a third word $w \in Q^n$, its **orbit region** relative to $(u, v)$ is the 5-tuple $\mathrm{reg} = (p, s, z, b_1, b_0)$ with $p + s + z = D$ and $b_1 + b_0 = n - D$:
- on $\mathrm{supp}(v)$: $p$ positions with $w_k = 1$, $s$ positions with $w_k \notin \{0, 1\}$, $z$ positions with $w_k = 0$;
- outside $\mathrm{supp}(v)$: $b_1$ positions with $w_k \ne 0$, $b_0$ positions with $w_k = 0$.

The number of words in $\mathrm{reg}$ is

```math
R = \mathrm{reg\_size}(q, \mathrm{reg}) = \frac{D!}{p!\,s!\,z!} (q - 2)^s \binom{n - D}{b_1} (q - 1)^{b_1}.
```

Let $c_{\mathrm{child}} = \mathrm{cls}(D, p+s+b_1, p+s, p)$ and $c_{\mathrm{parent}} = (0, D, D, 0)$ (or $c_0$ when $D=0$). By definition of $x$, the average number of codewords $w \in C$ lying in $\mathrm{reg}$ over all pairs $(u, v) \in C^2$ of distance $D$ equals $R \cdot x_{c_{\mathrm{child}}} / x_{c_{\mathrm{parent}}}$.

- **`parent`:** Every subset of $\mathrm{reg}$ has size at most $|\mathrm{reg}| = R$, giving $R x_{c_{\mathrm{child}}} \le R x_{c_{\mathrm{parent}}}$, i.e., $x_{c_{\mathrm{parent}}} - x_{c_{\mathrm{child}}} \ge 0$.
- **`local`:** If every distance-$\ge d$ subset $W \subseteq \mathrm{reg}$ satisfies $|W| \le B$, then averaging over $(u, v) \in C^2$ at distance $D$ yields

```math
  B \cdot x_{c_{\mathrm{parent}}} - R \cdot x_{c_{\mathrm{child}}} \ge 0.
```

  The verifier recomputes an upper bound $B_0 = \mathrm{reg\_bound}(q, d, \mathrm{reg})$ and accepts only if $R = \mathrm{reg\_size}(q, \mathrm{reg})$ and $B_0 \le B \le R$. Soundness of $\mathrm{reg\_bound}$ follows by induction on $n = p+s+z+b_1+b_0$:
  1. *Trivial:* $|W| \le R$.
  2. *Diameter:* On the $D$ positions of $\mathrm{supp}(v)$, two words in $\mathrm{reg}$ must share at least $\max(0, 2p - D, 2z - D)$ positions (when $m = 1$ symbol is allowed), and similarly outside $\mathrm{supp}(v)$ at least $\max(0, 2b_0 - (n - D))$ positions. Hence the maximum Hamming distance inside $\mathrm{reg}$ is at most $\mathrm{reg\_diameter}(q, \mathrm{reg})$. If $\mathrm{reg\_diameter}(q, \mathrm{reg}) < d$, then $|W| \le 1$.
  3. *Integral Plotkin count on $\mathrm{reg}$:* For each of the 5 coordinate-symbol groups $(k, L, m)$ (meaning every word in $\mathrm{reg}$ places $k$ symbols into $L \cdot m$ cells, where a cell is a pair $(\text{position}, \text{symbol})$), if $|W| = M$ words have cell multiplicities $m_c$ summing to $Mk$, then by convexity of $m \mapsto m^2$ on integers,

```math
     \sum_{c} m_c^2 \ge (Lm - r) f^2 + r (f + 1)^2,\qquad Mk = (Lm) f + r,\quad 0 \le r < Lm.
```

     Summing over all 5 groups gives the total number of coordinate agreements across ordered pairs of distinct words:

```math
     \sum_{w \ne w' \in W} (n - d_H(w, w')) = \sum_{\text{all cells } c} m_c(m_c - 1) = \sum_c m_c^2 - M n.
```

     Since $d_H(w, w') \ge d$ for all $w \ne w'$, this sum cannot exceed $M(M - 1)(n - d)$. Therefore the first $M \ge 2$ violating $\sum_g [(N_g - r_g) f_g^2 + r_g (f_g + 1)^2] - M n \le M(M - 1)(n - d)$ cannot occur, and by hereditariness $|W| \le M - 1$.
  4. *Johnson-type coordinate-symbol double counting:* For any group $(k, L, m)$ with $k \ge 1$, each of the $M$ words belongs to $k$ of the $L m$ cells of that group; by pigeonhole, some cell contains at least $\lceil M k / (Lm) \rceil$ words, which after deleting that coordinate form a distance-$\ge d$ code in the reduced region $\mathrm{reg} - e_{\mathrm{idx}}$. Hence $M \le \lfloor L m \cdot \mathrm{reg\_bound}(q, d, \mathrm{reg} - e_{\mathrm{idx}}) / k \rfloor$. $\square$

### 4.2 Anticode rows: `anticode`

Given pair distance $i$, a centre region type $c = (p_c, s_c, z_c, b_{1c}, b_{0c})$ with $p_c+s_c+z_c = i$ and $\sum c = n$, a free-position count vector $T = (T_0, \dots, T_4) \le c$, and an exterior radius $r \ge 0$, let $Q(c, T, r) \subseteq Q^n$ be the set of all words that may take arbitrary symbols on a fixed set of $|T| = \sum T_g$ coordinates (respecting the block partition $T$) and differ from the centre word $c$ in at most $r$ of the remaining $n - |T|$ coordinates.

- If $|T| + 2r \le d - 1$, then by the triangle inequality any two words in $Q(c, T, r)$ differ in at most $|T| + 2r < d$ coordinates, so $|C \cap Q(c, T, r)| \le 1$.
- If $r = 0$, every word of $C \cap Q(c, T, 0)$ agrees outside the $|T|$ free positions, so restriction to those $|T|$ positions is an injective isometry into $Q^{|T|}$. Hence $|C \cap Q(c, T, 0)| \le A_q(|T|, d) \le \mathrm{full\_plotkin}(q, |T|, d)$ (the integral Plotkin upper bound on $Q^{|T|}$, proved identically to Section 4.1(3) with $N_g = q$ per coordinate).

Counting the exact number $\mathrm{mult}(v)$ of words of $Q(c, T, r)$ in each triple class $v$ position-by-position and averaging over all pairs $(u, v) \in C^2$ at distance $i$ gives the valid inequality

```math
\beta \cdot x_{c_{\mathrm{parent}}} - \sum_{v} \mathrm{mult}(v)\, x_v \ge 0
```

whenever $\beta \ge \mathrm{anticode\_beta}(q, d, T, r)$. $\square$

### 4.3 Multi-region joint Plotkin rows: `union`

Let $\mathrm{regs} = (R^{(1)}, \dots, R^{(k)})$ be distinct orbit regions relative to a reference pair $(u, v)$ at distance $D$. For any code $C$ and any pair $(u, v) \in C^2$ at distance $D$, let $M_a = |C \cap R^{(a)}|$ be the occupancy of region $R^{(a)}$.
1. Each $M_a \le B_a = \min(\mathrm{reg\_size}(q, R^{(a)}), \mathrm{reg\_bound}(q, d, R^{(a)}))$.
2. For any two words $w \in R^{(a)}$ and $w' \in R^{(b)}$, their Hamming distance is at least the minimum possible distance between the two regions:

```math
   d_{\min}(R^{(a)}, R^{(b)}) = n - \sum_{g=0}^{4} \min(R^{(a)}_g, R^{(b)}_g).
```

   Since distinct codewords also satisfy $d_H(w, w') \ge d$, we have $d_H(w, w') \ge \max(d, d_{\min}(R^{(a)}, R^{(b)}))$.
3. Counting coordinate-symbol coincidences across the 5 groups $N = (D, D(q-2), D, (n-D)(q-1), n-D)$ with total group mass $\mathrm{mass}_g = \sum_a M_a R^{(a)}_g$ gives the exact lower bound $\sum_{g} [(N_g - r_g) f_g^2 + r_g(f_g + 1)^2] - (\sum_a M_a) n$ on $\sum_{w \ne w'} (n - d_H(w, w'))$, which must be at most

```math
   \sum_{a, b} \mathrm{pairs}(a, b)\, \bigl(n - \max(d, d_{\min}(R^{(a)}, R^{(b)}))\bigr),
```

   where $\mathrm{pairs}(a, a) = M_a(M_a - 1)$ and $\mathrm{pairs}(a, b) = M_a M_b$ ($a \ne b$).
4. Because every subset of $C \cap \bigcup_a R^{(a)}$ is also a distance-$\ge d$ code, every vector $M' \le M$ must also pass the joint integral Plotkin count. Thus $M$ belongs to the down-closed set $F'$ enumerated by `jp_down_set`.

Therefore, if $\alpha \in \mathbb{Z}_{\ge 0}^k$ and $\gamma \in \mathbb{Z}_{\ge 0}$ satisfy $\sum_{a=1}^k \alpha_a M_a \le \gamma$ for every $M \in F'$, then $\sum_a \alpha_a |C \cap R^{(a)}| \le \gamma$ for every pair $(u, v) \in C^2$ at distance $D$. Averaging over all such pairs yields

```math
\gamma \cdot x_{c_{\mathrm{parent}}} - \sum_{a=1}^{k} \alpha_a \cdot \mathrm{reg\_size}(q, R^{(a)})\, x_{\mathrm{class}(D, R^{(a)})} \ge 0. \qquad \square
```

### 4.4 Exhaustive cylinder-group rows: `cylgroup`

Fix pair distance $D$ and $0 \le t \le n - D$. For a pair $(u, v) \in C^2$ at distance $D$ (relabelled $u = 0^n, v = 1^D 0^{n-D}$) and a set $S$ of $t$ coordinates outside $\mathrm{supp}(v)$, the **cylinder** $\mathrm{Cyl}(u, v, S)$ consists of all words $w \in Q^n$ satisfying $w_k = u_k$ for all $k \notin \mathrm{supp}(v) \cup S$.
Restricting $C \cap \mathrm{Cyl}(u, v, S)$ to the $D + t$ positions $\mathrm{supp}(v) \cup S$ is an injective isometry into a distance-$\ge d$ code $C_{\mathrm{cyl}} \subseteq Q^{D+t}$ containing $0^{D+t}$ and $1^D 0^t$.

Every other word $w' \in C_{\mathrm{cyl}} \setminus \{0, v'\}$ has a cylinder type $\tau = (p, s, z, b_1)$ with $p + s + z = D$, $0 \le b_1 \le t$, $p + s + b_1 \ge d$, and $s + z + b_1 \ge d$. The stabilizer of $(0, v')$ in $\mathrm{Aut}(Q^{D+t})$ acts transitively on each type $\tau$, and the number of words of type $\tau$ in the cylinder is

```math
R^{\mathrm{cyl}}_\tau = \frac{D!}{p!\,s!\,z!} (q - 2)^s \binom{t}{b_1} (q - 1)^{b_1}.
```

The verifier exhaustively enumerates the complete set $F$ of realizable type-count vectors $N = (N_\tau)$ of all distance-$\ge d$ codes in $Q^{D+t}$ containing $0$ and $1^D 0^t$ (starting from one representative per type by transitivity, plus the zero vector). If $\sum_\tau \alpha_\tau N_\tau \le \gamma$ for all $N \in F$ (with $\alpha_\tau \ge 0$), then this holds for every $(u, v, S)$. Averaging over all $\binom{n-D}{t}$ choices of $S$ and using the exact counting identity

```math
\binom{n - D - b_1}{t - b_1} R_\tau = \binom{n - D}{t} R^{\mathrm{cyl}}_\tau,
```

where $R_\tau = \mathrm{reg\_size}(q, (p, s, z, b_1, n - D - b_1))$, yields

```math
\gamma \cdot x_{c_{\mathrm{parent}}} - \sum_{\tau} \alpha_\tau R^{\mathrm{cyl}}_\tau\, x_{\mathrm{class}(D, \tau)} \ge 0. \qquad \square
```

### 4.5 Anchored integer-variance rows: `intvar`, `intvar2`, `ivx`, `intvar3`

All four families rely on the elementary integer identity:

```math
\forall Y, \kappa \in \mathbb{Z},\qquad (Y - \kappa)(Y - \kappa - 1) = Y^2 - (2\kappa + 1) Y + \kappa(\kappa + 1) \ge 0.
```

Because $Y$ is an integer linear combination of codeword indicator variables around an anchored codeword $u \in C$, expanding $Y^2$ produces a sum over ordered pairs $(v, w) \in (C \setminus \{u\})^2$ (including $v = w$). Summing over all $u \in C$ and all test objects $\tau \in \mathcal{T}(u)$ (with $|\mathcal{T}(u)| = Z$ independent of $u$) and dividing by $|C|$ yields a linear inequality in the pair and triple variables $x$:

```math
Q(x) - (2\kappa + 1) P(x) + \kappa(\kappa + 1) Z \ge 0,
```

valid for **every** non-empty code $C$ with **no** assumption on $|C|$:

1. **`intvar2` (and its $b=0$ specialization `intvar`):** $\mathcal{T}(u) = \binom{[n]}{t}$, $Z = \binom{n}{t}$. For $S \in \mathcal{T}(u)$ and integer weights $c(a, b)$:

```math
   Y(u, S) = \sum_{v \in C \setminus \{u\}} c\bigl(|\mathrm{supp}(v - u) \cap S|,\ |\mathrm{supp}(v - u) \setminus S|\bigr).
```

   The linear term counts $\binom{k}{a}\binom{n-k}{t-a}$ subsets $S$ per word at distance $k = a + b$; the quadratic term counts $\mathrm{pair\_sets}(n, t; i, j, t'; a_1, a_2) = |\{S \in \binom{[n]}{t} : |S \cap A| = a_1, |S \cap B| = a_2\}|$ for $|A|=i, |B|=j, |A \cap B|=t'$, weighted by $\gamma(q, n; i, j, t', p')$.
2. **`ivx`:** Same test set $\mathcal{T}(u) = \binom{[n]}{t}$, $Z = \binom{n}{t}$, indexed equivalently by $(k, e) = (d_H(u, v), |\mathrm{supp}(v - u) \setminus S|)$, i.e., $a = k - e$, $b = e$.
3. **`intvar3`:** $\mathcal{T}(u) = \{z \in Q^n : d_H(u, z) = s\}$, $Z = \binom{n}{s}(q - 1)^s$. For integer weights $c(k, e)$:

```math
   Y(u, z) = \sum_{v \in C \setminus \{u\}} c\bigl(d_H(u, v),\ d_H(z, v)\bigr).
```

   The number of words $z$ with $(d_H(z, u), d_H(z, v), d_H(z, w)) = (s, e_1, e_2)$ depends only on the orbit $(i, j, t', p')$ of $(u, v, w)$ and is computed exactly by convolving the five closed multinomial tables for the five coordinate types of $(u, v, w)$. $\square$

---

## 5. Soundness Proofs of Lower-Size Conditional (**GE**, $|C| \ge N$) Row Families

Fix any code $C \subseteq Q^n$ with $d(C) \ge d$ and $|C| = M \ge N \ge 1$.
For any finite test set $\mathcal{T}$ and integer test statistics $Y_\tau \in \mathbb{Z}$ ($\tau \in \mathcal{T}$) satisfying $\sum_{\tau \in \mathcal{T}} Y_\tau = W \cdot M$, we have for every integer $\kappa$:

```math
0 \le \sum_{\tau \in \mathcal{T}} (Y_\tau - \kappa)(Y_\tau - \kappa - 1) = \sum_{\tau \in \mathcal{T}} Y_\tau^2 - (2\kappa + 1) W M + \kappa(\kappa + 1) |\mathcal{T}|.
```

Because $\kappa(\kappa + 1) \ge 0$ for every integer $\kappa$ and $0 < N \le M$, multiplying by $N$ and using $N \cdot \kappa(\kappa + 1) |\mathcal{T}| \le M \cdot \kappa(\kappa + 1) |\mathcal{T}|$ yields

```math
0 \le N \cdot \frac{1}{M} \sum_{\tau \in \mathcal{T}} Y_\tau^2 - N (2\kappa + 1) W + \kappa(\kappa + 1) |\mathcal{T}|. \tag{$\star$}
```

Note that $(\star)$ fails in general when $M < N$.

### 5.1 Unanchored cylinder coset occupancy: `condcyl`

Let $\mathcal{T}$ be the set of all pairs $(S, \text{coset})$ where $S \in \binom{[n]}{t}$ ($1 \le t \le n - 1$) and the coset fixes the $n - t$ positions outside $S$, so $|\mathcal{T}| = \binom{n}{t} q^{n-t}$. Let $Y_\tau = |C \cap \tau|$ be the occupancy of coset $\tau$. Then $\sum_\tau Y_\tau = \binom{n}{t} M$ (so $W = \binom{n}{t}$), and

```math
\frac{1}{M} \sum_{\tau \in \mathcal{T}} Y_\tau^2 = \frac{1}{M} \sum_{u, v \in C} |\{S \in \binom{[n]}{t} : \mathrm{supp}(v - u) \subseteq S\}| = \binom{n}{t} + \sum_{k=d}^{t} A_k \binom{n - k}{t - k}.
```

Substituting into $(\star)$ with $\kappa = a \ge 0$ gives

```math
N \left[\sum_{k=d}^{t} A_k \binom{n - k}{t - k} - 2a \binom{n}{t}\right] + a(a + 1)\binom{n}{t} q^{n-t} \ge 0. \qquad \square
```

### 5.2 General weighted unanchored cylinder occupancy: `ivu`

Let $\mathcal{T} = \binom{[n]}{t} \times Q^n$ ($0 \le t \le n$), so $|\mathcal{T}| = \binom{n}{t} q^n$. For integer weights $w(a, b)$ ($0 \le a \le t$, $0 \le b \le n - t$), define

```math
Y(S, c) = \sum_{v \in C} w\bigl(|\{k \in S : v_k \ne c_k\}|,\ |\{k \notin S : v_k \ne c_k\}|\bigr) \in \mathbb{Z}.
```

For each fixed $v \in C$ and $S$, summing $w(a, b)$ over all $c \in Q^n$ gives $W_1 = \sum_{a,b} w(a,b)\binom{t}{a}(q-1)^a \binom{n-t}{b}(q-1)^b$, so $\sum_{S, c} Y(S, c) = \binom{n}{t} W_1 M$.
For any two words $u, v \in C$ at distance $k = d_H(u, v)$, summing $w(a_1, b_1) w(a_2, b_2)$ over all $(S, c)$ gives

```math
K(k) = \sum_{j = \max(0, k-(n-t))}^{\min(k, t)} \binom{k}{j}\binom{n-k}{t-j} \sum_{(a_1, b_1), (a_2, b_2)} w(a_1, b_1) w(a_2, b_2)\, H_{q,t,j}(a_1, a_2)\, H_{q,n-t,k-j}(b_1, b_2),
```

where $H_{q,m,r}(i_1, i_2) = |\{z \in Q^m : d_H(x, z) = i_1, d_H(y, z) = i_2\}|$ for $d_H(x, y) = r$. Thus $\frac{1}{M} \sum_{S, c} Y(S, c)^2 = \sum_{k=0}^{n} K(k) A_k$ (with $A_0 = 1$). Applying $(\star)$ yields

```math
N \sum_{k=0}^{n} K(k) A_k - N (2\kappa + 1)\binom{n}{t} W_1 + \kappa(\kappa + 1)\binom{n}{t} q^n \ge 0. \qquad \square
```

### 5.3 Subgroup coset occupancy via MacWilliams identity: `ivw`

Equip the alphabet $Q$ with the finite abelian group structure $\mathbb{Z}_q$ (for prime $q$) or $\mathbb{Z}_2 \times \mathbb{Z}_2$ (for $q = 4$), with non-degenerate symmetric bilinear pairing $\langle \cdot, \cdot \rangle$. Given generators of a subgroup $D \le Q^n$, let $W = D^\perp = \{x \in Q^n : \forall y \in D,\ \langle y, x \rangle = 0\}$ be its annihilator. The $|D| = q^n / |W|$ cosets of $W$ partition $Q^n$.

By the MacWilliams identity, the weight distribution $A_W(k) = |\{x \in W : \mathrm{wt}(x) = k\}|$ is given exactly by

```math
A_W(k) = \frac{1}{|D|} \sum_{j=0}^{n} A_D(j)\, K_k(j; n, q),
```

where $K_k(j; n, q) = [z^k](1 - z)^j (1 + (q-1)z)^{n-j}$ is the $q$-ary Krawtchouk polynomial.

For any monomial isometry $g$ (coordinate permutation and coordinatewise group automorphism), the coset occupancies $m_c(g) = |g(C) \cap (c + W)|$ satisfy $\sum_c m_c(g) = M$ and $\sum_c m_c(g)^2 = |\{(u, v) \in C^2 : g(u) - g(v) \in W\}|$. Applying $(\star)$ to each $g$ and averaging over all monomial isometries $g$ — which act transitively on each nonzero distance shell $\{x \in Q^n : \mathrm{wt}(x) = k\}$ — sends the indicator $\mathbf{1}_{g(u)-g(v) \in W}$ to $A_W(k) / \binom{n}{k}(q-1)^k$. Hence $\frac{1}{M}\mathbb{E}_g[\sum_c m_c(g)^2] = \sum_{k=0}^{n} A_W(k)\, a_k$ (with $a_0 = 1$), yielding

```math
N \sum_{k=0}^{n} A_W(k)\, a_k - N(2\kappa + 1) + \kappa(\kappa + 1)|D| \ge 0. \qquad \square
```

### 5.4 Triple-level size lower inequality: `fixge`

For every codeword $u \in C$, let $A_k(u) = |\{v \in C : d_H(u, v) = k\}|$. Because every $u \in C$ sees exactly $\sum_{k \ge 1} A_k(u) = |C| - 1$ other codewords,

```math
T_i := \frac{1}{|C|} \sum_{u \in C} A_i(u) \sum_{j=1}^{n} A_j(u) = (|C| - 1)\, \frac{1}{|C|} \sum_{u \in C} A_i(u) = (|C| - 1)\, A_i.
```

On the other hand, expanding $A_i(u) A_j(u)$ over ordered pairs $(v, w)$ around $u$ expresses $T_i$ linearly in the triple variables:

```math
T_i = \sum_{j=1}^{n} \sum_{t, p} \gamma(q, n; i, j, t, p)\, x_{\mathrm{cls}(i, j, t, p)}.
```

Therefore, $T_i - (N - 1) A_i = (|C| - N) A_i$. Since $A_i \ge 0$, for every code with $|C| \ge N$:

```math
\text{`fixge`:}\qquad T_i - (N - 1) A_i \ge 0. \qquad \square
```

### 5.5 Capped cubic cylinder occupancy: `capc`

Fix $1 \le t \le n$, an integer $\kappa \ge 0$, and an integer cap $B$ satisfying $B \ge A_q(t, d)$. For every pair $(S, c) \in \binom{[n]}{t} \times Q^n$, let $\mathrm{Cyl}(S, c) = \{v \in Q^n : \forall k \notin S,\ v_k = c_k\}$ and let $m(S, c) = |C \cap \mathrm{Cyl}(S, c)| \in \mathbb{Z}_{\ge 0}$.

1. **Cylinder cap bound ($m(S, c) \le B$):** Two distinct words in $C \cap \mathrm{Cyl}(S, c)$ agree on all coordinates outside $S$, so restricting them to $S$ yields an injective isometry into a distance-$\ge d$ code in $Q^t$. Therefore $m(S, c) \le A_q(t, d) \le B$.
2. **Cubic non-negativity:** Since $m(S, c)$ is an integer with $m(S, c) \le B$, we have $(B - m) \ge 0$ and $(m - \kappa)(m - \kappa - 1) \ge 0$, hence

```math
   \sum_{S \in \binom{[n]}{t}} \sum_{c \in Q^n} \bigl(B - m(S, c)\bigr)\bigl(m(S, c) - \kappa\bigr)\bigl(m(S, c) - \kappa - 1\bigr) \ge 0.
```

3. **Reduction to three-point variables:** Split the sum into $B \sum_{S,c} (m - \kappa)(m - \kappa - 1) - \sum_{S,c} m(m - \kappa)(m - \kappa - 1)$.
   - The first term equals $B \cdot \mathrm{ivu\_sum}(C; t, \kappa)$ (with plain cylinder weights $w(a, 0) = 1$ for $0 \le a \le t$).
   - In the second term, each codeword $u \in C$ belongs to $\mathrm{Cyl}(S, c)$ for exactly $q^t$ choices of $c \in Q^n$ (arbitrary on $S$, equal to $u$ outside $S$), and for every such $(S, c)$ the remaining codewords in $\mathrm{Cyl}(S, c)$ are precisely $Y(u, S) = m(S, c) - 1 = |\{v \in C \setminus \{u\} : \mathrm{supp}(v - u) \subseteq S\}|$. Thus

```math
     \sum_{S, c} m(m - \kappa)(m - \kappa - 1) = q^t \sum_{u \in C} \sum_{S \in \binom{[n]}{t}} (Y(u, S) - (\kappa - 1))(Y(u, S) - \kappa) = q^t M \cdot \mathrm{intvar}(x; t, \kappa - 1),
```

     where `intvar` has uniform weights $c_1 = \dots = c_t = 1$, $c_{t+1} = \dots = c_n = 0$.
   - Dividing by $M = |C|$ and using $N \le M$ on the non-negative constant term $B \kappa(\kappa+1)\binom{n}{t} q^n / M \le B \kappa(\kappa+1)\binom{n}{t} q^n / N$ (equivalently multiplying by $N$ and using $N \le M$) gives the valid **GE** inequality

```math
     B \cdot \mathrm{ivu}_{\mathrm{plain}}(N, t, \kappa) - N q^t \cdot \mathrm{intvar}_{\mathrm{unit}}(t, \kappa - 1) \ge 0.
```

4. **Elementary verification of the cap $B \ge \mathrm{cap\_full}(q, t, d) \ge A_q(t, d)$:**
   `verify_all.py` accepts a `capc` row ONLY if $B \ge \mathrm{cap\_full}(q, t, d)$, defined recursively by elementary bounds:
   - $A_q(t, d) = 1$ for $t < d$,
   - Singleton bound: $A_q(t, d) \le q^{t - d + 1}$ (projection onto any $t - d + 1$ coordinates is injective),
   - Integral Plotkin bound: $\mathrm{plotkin\_cap}(q, t, d)$ (first $m \ge 2$ with $t[(q-r)f^2 + r(f+1)^2] - mt > m(m-1)(t-d)$, where $m = qf + r$, gives $A_q(t, d) \le m - 1$),
   - One-coordinate splitting: $A_q(t, d) \le q \cdot A_q(t - 1, d)$ for $t > d$.

   Across the entire release, exactly five `(q, t, d, B)` tuples appear in `capc` rows, and every single one is proved directly by the integral Plotkin bound (with Singleton matching the two $t = d$ cases):
   - **$A_4(4, 4) \le 4$** (`B = 4`): at $m = 5$ ($f=1, r=1$), $4(3\cdot 1^2 + 1\cdot 2^2) - 20 = 8 > 0 = 5\cdot 4\cdot(4-4)$ (also Singleton $4^{4-4+1} = 4$).
   - **$A_4(6, 5) \le 9$** (`B = 9`): at $m = 10$ ($f=2, r=2$), $6(2\cdot 2^2 + 2\cdot 3^2) - 60 = 96 > 90 = 10\cdot 9\cdot(6-5)$.
   - **$A_4(6, 6) \le 4$** (`B = 4`): at $m = 5$ ($f=1, r=1$), $6(3\cdot 1^2 + 1\cdot 2^2) - 30 = 12 > 0 = 5\cdot 4\cdot(6-6)$.
   - **$A_4(7, 6) \le 8$** (`B = 8`): at $m = 9$ ($f=2, r=1$), $7(3\cdot 2^2 + 1\cdot 3^2) - 63 = 84 > 72 = 9\cdot 8\cdot(7-6)$.
   - **$A_5(5, 5) \le 5$** (`B = 5`): at $m = 6$ ($f=1, r=1$), $5(4\cdot 1^2 + 1\cdot 2^2) - 30 = 10 > 0 = 6\cdot 5\cdot(5-5)$ (also Singleton $5^{5-5+1} = 5$). $\square$

---

## 6. Soundness Proofs of Upper-Size Conditional (**LE**, $|C| \le N$) Row Families

Fix any code $C \subseteq Q^n$ with $d(C) \ge d$ and $|C| \le N$.

1. **`size`:** Since $|C| = 1 + \sum_{l=d}^{n} \binom{n}{l}(q - 1)^l a_l \le N$,

```math
   N - |C|(x) = (N - 1) - \sum_{l=d}^{n} \binom{n}{l}(q - 1)^l a_l \ge 0.
```

2. **`fixle`:** By the identity $T_i = (|C| - 1) A_i$ proved in Section 5.4, $(N - 1) A_i - T_i = (N - |C|) A_i \ge 0$ whenever $|C| \le N$. $\square$

---

## 7. Elementary Adjacent-Cell Derivations Checked by `verify_all.py`

For all $q \ge 2$ and $n \ge d \ge 2$:
1. **Symbol splitting:** Partitioning a code $C \subseteq Q^n$ by its last coordinate into $q$ subcodes and dropping that coordinate yields $q$ codes of length $n - 1$ and distance $\ge d$, so

```math
   A_q(n, d) \le q \cdot A_q(n - 1, d).
```

2. **Coordinate puncturing:** Deleting one coordinate from a code $C \subseteq Q^n$ of minimum distance $d \ge 2$ keeps all codewords distinct and reduces pairwise distance by at most $1$, so

```math
   A_q(n, d) \le A_q(n - 1, d - 1).
```

`verify_all.py` verifies that no one-step derivation from the public reference table or from any certified bound produces a tighter bound than any certified cell in this archive, and that no certified upper bound contradicts any known lower bound directly or via one-step propagation.
