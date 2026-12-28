# Clean-Room Replay Specification — Constant `102f` (Regular Tetrahedron Translative Packing Upper Bound, `v2.0.0`, $s = 8/9$)

This document specifies the exact mathematical contract and raw JSON schema required to independently verify our Constant `102f` (`v2.0.0`) upper bound **from scratch without reading any reference verifier code**, alongside the self-contained Lean 4.36.0 kernel proof.

## 1. Pinned Artifacts & Cryptographic Hashes

| Artifact | Path / Upstream Anchor | SHA-256 |
|---|---|---|
| Raw exact integer certificate (bundled) | `certificate/cert_102f_D19_s8_9.json` | `50376c1ba2b4436ad1d42fd2a1650ce6a513a489c254593e887815519f67cf56` |
| Unmodified upstream reference verifier (not bundled; authored by Nakul Tiruviluamala, `[Tir2026-102f]`) | [`theslyprofessor/opt-certs-2026-12 @ 2c23ad9/C_102f_ub_v1/verify_102f.py`](https://github.com/theslyprofessor/opt-certs-2026-12/blob/2c23ad9e8aaf3cea253842fe8b0950d6d6e2f8d3/C_102f_ub_v1/verify_102f.py) | `067f16311ec87699c6cf3afd848f3a6b3e981df7a1fc179ec5e7f95df16d6226` |
| Lean 4.36.0 formalization | `Challenge.lean`, `Solution.lean`, `Tet/*.lean` | `lake --wfail build` + `lake env leanchecker --fresh -v Solution` |

## 2. Exact Mathematical Statement & Parameters

- **Constant:** `102f` — supremum 3D translative packing density $\delta_T(T)$ of the regular tetrahedron $T = \operatorname{conv}\{(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\} \subset \mathbb{R}^3$.
- **Claimed proved rational upper bound:** $\delta_T(T) \le \frac{367354766}{1000000000} = \frac{183677383}{500000000} = 0.367354766$ (exact rational ceiling at 12 decimals: `0.367354765890`; implies $\delta_T(K_{\mathrm{co}}) \le \frac{183677383}{200000000} = 0.918386915$ for regular cuboctahedra).
- **Cohn–Elkies witness & Fourier dual:** $f(x) = P(\sqrt{\pi}\,x)\, e^{-\pi \|x\|^2}$ and $\hat{f}(u) = Q(\sqrt{\pi}\,u)\, e^{-\pi \|u\|^2}$ (under the unitary Fourier convention $\hat{f}(u) = \int_{\mathbb{R}^3} f(x)\, e^{-2\pi i \langle x, u \rangle}\, dx$, where $H_{2a}(\sqrt{2\pi}\, x_j)\, e^{-\pi x_j^2}$ has eigenvalue $(-1)^a$).
- **Cohn–Elkies scale:** $s = \frac{8}{9}$ (`s_num = 8`, `s_den = 9`, matching the primal-dual self-balanced Groemer–Hoylman scale $\alpha = (8/9)^2 = 64/81$ of `[Col2026-102f]`), so the forbidden difference-body exterior is $\|z\|_\infty \ge 2s = \frac{16}{9}$ or $\|z\|_1 \ge 4s = \frac{32}{9}$, and the Cohn–Elkies density prefactor is $\frac{(2s)^3 / 3}{\pi^{3/2}} = \frac{4096 / 2187}{\pi \sqrt{\pi}}$.
- **Polynomial degree:** $D = 19$ in $(z_0^2, z_1^2, z_2^2)$ (total degree $2D = 38$).
- **Common exact integer scales:**
  - `D_Q = 2^147 = 178405961588244985132285746181186892047843328`
  - `S_W_bits = 50` (`S_W = 2^50`)
  - `E_max = 39` (maximum exponent in `exps`), so `rhs_scale = 2^(S_W_bits + 2*E_max) = 2^128` and `OUTER_SCALE = D_Q / rhs_scale = 524288` (`2^19`) exactly.
  - `psd_shift_bits = 44` (`S_PSD = 2^44`, `S2 = 2^88`).
- **Origin values (exact reduced rationals):**
  - $f(0) = \frac{10816553916347403913835243613}{9903520314283042199192993792}$
  - $\hat{f}(0) = \frac{20282409603651619574741739318949}{20282409603651670423947251286016}$
- **Rational $\pi^{3/2}$ lower bound:** $\pi \sqrt{\pi} > \frac{1392081999207926961}{250000000000000000}$ (follows immediately from $3.14159265358979323846 < \pi$ by squaring both sides).

## 3. Raw Certificate JSON Schema (`cert_102f_D19_s8_9.json`)

Reject any floating-point or non-finite JSON literal (`parse_float` / `parse_constant` must fail). All numeric entries are exact arbitrary-precision integers:

- Top-level scalar metadata: `problem`: `"102f"`, `bound_num`: `367354766`, `bound_den`: `1000000000`, `D`: `19`, `s_num`: `8`, `s_den`: `9`, `D_Q`: `2^147`, `S_W_bits`: `50`, `psd_shift_bits`: `44`.
- `W_int`: dict mapping the 10 $B_3$ irrep names to symmetric integer $n_\rho \times n_\rho$ matrices (`644` rows total):

| Irrep $\rho$ | Dimension $n_\rho$ | Component weights $w_{\rho,c}$ |
|---|---|---|
| `A1g` | 53 | `[1]` |
| `A2g` | 23 | `[1]` |
| `Eg` | 72 | `[3, 1]` |
| `A1u` | 41 | `[1]` |
| `A2u` | 16 | `[1]` |
| `Eu` | 54 | `[3, 1]` |
| `T1u` | 125 | `[1, 1, 1]` |
| `T2u` | 95 | `[1, 1, 1]` |
| `T2g` | 95 | `[1, 1, 1]` |
| `T1g` | 70 | `[1, 1, 1]` |

- **Physicist Hermite recurrence:** $H_0(x) = 1$, $H_1(x) = 2x$, $H_{n+1}(x) = 2x H_n(x) - 2n H_{n-1}(x)$.
- **Exact deterministic $B_3$ irrep basis formulas:** Each basis row $r$ of component $c$ is a linear combination $\sum_{(co,a,b,k)} co\, H_a(w_0) H_b(w_1) H_k(w_2)$, scaled by $2^{-e_{\rho,r}}$ via `exps[rho][r]` ($0 \le e_{\rho,r} \le 39$, so clearing $2^{E_{\max}}$ multiplies row $r$ by $2^{E_{\max} - e_{\rho,r}}$):
  $$Q_{\mathrm{Gram}}(w) = \frac{1}{2^{S_W}} \sum_{\rho} \sum_{c} w_{\rho,c}\, \tilde{v}_{\rho,c}(w)^\top W_\rho \tilde{v}_{\rho,c}(w), \qquad \tilde{v}_{\rho,c,r}(w) = 2^{-e_{\rho,r}} \sum_{(co,a,b,k)} co\, H_a(w_0) H_b(w_1) H_k(w_2).$$
  The rows inside each irrep are constructed in exact nested loop order:
  1. **1D and 2D irreps (`A1g`, `A2g`, `Eg` for `par = 0`; `A1u`, `A2u`, `Eu` for `par = 1`):** iterate `a` in `range(par, D+1, 2)`, `b` in `range(par, a+1, 2)`, `c` in `range(par, b+1, 2)` with `a + b + c <= D`:
     - `A1*` (`comps = [a1]`): append `[(1, x, y, z) for (x, y, z) in perms_distinct(a, b, c)]` (sum over the 1, 3, or 6 distinct permutations of `(a, b, c)`).
     - `A2*` (`comps = [a2]`): when `a > b > c`, append `[(1, a, b, c), (-1, b, a, c), (1, b, c, a), (-1, c, b, a), (1, c, a, b), (-1, a, c, b)]`.
     - `E*` (`comps = [e0, e1]`):
       - if `a == b == c`: append nothing.
       - if `a > b == c`: append `[(1, a, b, b), (-1, b, a, b)]` to `e0` and `[(1, a, b, b), (1, b, a, b), (-2, b, b, a)]` to `e1`.
       - if `a == b > c`: append `[(1, c, a, a), (-1, a, c, a)]` to `e0` and `[(1, c, a, a), (1, a, c, a), (-2, a, a, c)]` to `e1`.
       - if `a > b > c`: emit **two** rows in order:
         - row 1: `e0 += [[(1, c, a, b), (1, c, b, a), (-1, a, c, b), (-1, b, c, a)]]`, `e1 += [[(1, c, a, b), (1, c, b, a), (1, a, c, b), (1, b, c, a), (-2, a, b, c), (-2, b, a, c)]]`;
         - row 2: `e0 += [[(1, c, a, b), (-1, c, b, a), (1, b, c, a), (-1, a, c, b), (-2, a, b, c), (2, b, a, c)]]`, `e1 += [[(-3, c, a, b), (3, c, b, a), (3, b, c, a), (-3, a, c, b)]]`.
  2. **3D irreps (`(par_a, par_bc) = (1, 0)` for `sym = T1u, anti = T2u`; `(0, 1)` for `sym = T2g, anti = T1g`):** iterate `a` in `range(par_a, D+1, 2)`, `b` in `range(par_bc, D+1-a, 2)`, `c` in `range(par_bc, min(b, D-a-b)+1, 2)`:
     - if `b == c`: append `[(1, a, b, b)]` to `s0`, `[(1, b, a, b)]` to `s1`, `[(1, b, b, a)]` to `s2`.
     - if `b > c`:
       - symmetric (`T1u`/`T2g`, `comps = [s0, s1, s2]`): `s0 += [[(1, a, b, c), (1, a, c, b)]]`, `s1 += [[(1, b, a, c), (1, c, a, b)]]`, `s2 += [[(1, b, c, a), (1, c, b, a)]]`;
       - antisymmetric (`T2u`/`T1g`, `comps = [t0, t1, t2]`): `t0 += [[(1, a, b, c), (-1, a, c, b)]]`, `t1 += [[(1, c, a, b), (-1, b, a, c)]]`, `t2 += [[(1, b, c, a), (-1, c, b, a)]]`.
- `exps`: dict mapping each irrep $\rho$ to a length-$n_\rho$ list of nonnegative integers $e_{\rho,r} \le 39$.
- `delta_hints`: dict mapping each irrep $\rho$ to a positive integer shift $\delta_\rho$ used in integer Cholesky factorization of $S_{\mathrm{PSD}}^2 W_\rho - \delta_\rho I$.
- `q_int`: list of `314` quadruples `[k1, k2, k3, q_val]` ($k_1 \ge k_2 \ge k_3 \ge 0$, $k_1 + k_2 + k_3 \le 19$) defining
  $$Q(w) = \frac{1}{D_Q} \sum_{(k_1,k_2,k_3,q)} q \sum_{(a,b,c) \in \mathrm{Orbit}(k_1,k_2,k_3)} H_{2a}(\sqrt{2}\, w_0) H_{2b}(\sqrt{2}\, w_1) H_{2c}(\sqrt{2}\, w_2)$$
  where $\mathrm{Orbit}(k_1, k_2, k_3)$ is the set of **distinct** permutations of $(k_1, k_2, k_3)$ (cardinality `1`, `3`, or `6`), and $P(z)$ multiplies each orbit term by $(-1)^{k_1+k_2+k_3}$ (the Fourier eigenfunction sign of $H_{2a}(\sqrt{2\pi}\, x) e^{-\pi x^2}$).
- `chart2_polya_k`: `0` (no Pólya degree elevation).
- `chart2_tree`: `[1, 2, [1, 2, -1, -1], -1]` — binary simplex-subdivision tree with `3` leaves (`2` splits, max depth `2`), where `-1` denotes a leaf with all barycentric coefficients $\le -1$, and `[p, q, left, right]` denotes an exact midpoint bisection of the edge $(\lambda_p, \lambda_q)$ with `left` certifying $\lambda_p \ge \lambda_q$ (substituting $\lambda_p \leftarrow \lambda_p' + \frac{1}{2}\lambda_q'$, $\lambda_q \leftarrow \frac{1}{2}\lambda_q'$, scaled by $2^{2D}$ to remain exact integer, so the midpoint vertex is $\frac{1}{2}V_p + \frac{1}{2}V_q$ and $\lambda_p' = \lambda_p - \lambda_q$, $\lambda_q' = 2\lambda_q$) and `right` certifying $\lambda_q \ge \lambda_p$. Applying the second split `[1, 2, -1, -1]` inside `left` bisects along $\lambda_1' = \lambda_2' \iff \lambda_1 = 3\lambda_2$ (vertex $\frac{3}{4}V_1 + \frac{1}{4}V_2$), so the `3` JSON midpoint-bisection leaves partition the Chart 2 simplex into $3\lambda_2 \le \lambda_1$ (`LL`), $\lambda_2 \le \lambda_1 \le 3\lambda_2$ (`LR`), and $\lambda_1 \le \lambda_2$ (`R`).
- `chart1_tree`: binary partition tree over $[0,1]^3$ in $(T, U_1, U_2) = (t^2, u_1^2, u_2^2)$ where $z_0 = 2s/t$, $z_1 = 2s u_1 / t$, $z_2 = 2s u_1 u_2 / t$: `-1` denotes a leaf with all tensor-Bernstein coefficients $\le -1$, and `[axis, left, right]` (with `axis` $\in \{0, 1, 2\}$ corresponding to $T, U_1, U_2$ respectively) bisects the selected coordinate at its exact midpoint via exact integer de Casteljau scaling by $2^D$. This JSON tree has **`1,851` leaves (`1,850` splits, max depth `26`)**.

> **Chart 1 & Chart 2 Parameterization Note (JSON vs Lean 4):** Both the JSON certificate and the Lean 4.36.0 proof certify negativity of the **exact same polynomial $P(z)$** on the entire exterior:
> - **Chart 1** ($z_0 \ge 16/9$, $0 \le z_2 \le z_1 \le z_0$): `cert_102f_D19_s8_9.json` uses the `[0, 1]^3` tensor Bernstein tree in $(T, U_1, U_2)$ (`1,851` leaves), whereas `Tet/BernBridge.lean` and `Tet/CertExt1*.lean` use a `2D-simplex × 1D-interval` ($\Delta_2 \times [0, 1]$) triangular-radial Bernstein tree (`295` checkpoints across `25` grid shards, `663` leaves across `16` worker shards, `BIAS1 = 2^68`).
> - **Chart 2** ($0 \le z_2 \le z_1 \le z_0 \le 16/9$, $z_0+z_1+z_2 \ge 32/9$): `cert_102f_D19_s8_9.json` uses exact midpoint bisection (`3:1` boundary: $3\lambda_2 \le \lambda_1$, $\lambda_2 \le \lambda_1 \le 3\lambda_2$, $\lambda_1 \le \lambda_2$), whereas `Tet/Chart2Core.lean` uses unscaled projective 2-splitting ($\lambda_1 = u + v, \lambda_2 = v$ then $u = x + y$, giving the `2:1` boundary: $2\lambda_2 \le \lambda_1$, $\lambda_2 \le \lambda_1 \le 2\lambda_2$, $\lambda_1 \le \lambda_2$). Both partitions certify all `31,980` degree-38 coefficients $\le -1$ on the same Chart 2 polynomial.

## 4. Clean-Room Verification Steps (Zero Floats)

1. **Gram PSD:** For each irrep $\rho$, verify $W_\rho$ is symmetric and compute integer lower-triangular $L_\rho$ via Newton `isqrt` Cholesky on $2^{88} W_\rho - \delta_\rho I$. Verify $E = 2^{88} W_\rho - L_\rho L_\rho^\top$ is diagonally dominant ($E_{ii} \ge \sum_{j \ne i} |E_{ij}|$ and $E_{ii} \ge 0$), proving $W_\rho \succeq 0$ by Gershgorin.
2. **Exact Polynomial Identity ($Q_{\mathrm{Gram}} \equiv Q_{\mathrm{Hermite}}$):** Both sides are $B_3$-invariant even polynomials of total degree $\le 19$ in $(w_0^2, w_1^2, w_2^2)$. Evaluate the cleared-denominator integers $\mathrm{lhs} = 2^{S_W + 2 E_{\max}}\, Q_{\mathrm{Gram}}(i,j,k) = \mathrm{rhs\_scale} \cdot Q_{\mathrm{Gram}}(i,j,k)$ and $\mathrm{rhs} = D_Q \cdot Q_{\mathrm{Hermite}}(i,j,k)$ on the `314` sorted integer nodes $0 \le k \le j \le i$, $i+j+k \le 19$ (since $\{0^2, 1^2, \dots, 19^2\}$ are 20 distinct nodes, simplicial Lagrange interpolation guarantees identity on $\mathbb{R}^3$). Confirm `lhs * D_Q == rhs * rhs_scale` at every node.
3. **Origin & Cohn–Elkies Inequality:** Compute exact integers $P(0) \cdot D_Q > 0$ and $Q(0) \cdot D_Q > 0$ and verify $\frac{4096}{2187} \cdot \frac{250000000000000000}{1392081999207926961} \cdot \frac{P(0)}{Q(0)} \le \frac{367354766}{1000000000}$.
4. **Chart 2 Exterior Negativity ($0 \le z_2 \le z_1 \le z_0 \le \frac{16}{9}$, $z_0+z_1+z_2 \ge \frac{32}{9}$):** Express $(3 s_{\mathrm{den}})^{38} D_Q P(z(\lambda)) = 27^{38} D_Q P(z(\lambda))$ as a homogeneous degree-38 polynomial in the 4 barycentric coordinates $(\lambda_0, \lambda_1, \lambda_2, \lambda_3)$ of the simplex with vertices $V_0 = (2s,2s,2s) = (\frac{16}{9},\frac{16}{9},\frac{16}{9})$, $V_1 = (\frac{4}{3}s,\frac{4}{3}s,\frac{4}{3}s) = (\frac{32}{27},\frac{32}{27},\frac{32}{27})$, $V_2 = (2s,2s,0) = (\frac{16}{9},\frac{16}{9},0)$, $V_3 = (2s,s,s) = (\frac{16}{9},\frac{8}{9},\frac{8}{9})$ (homogenizing each degree-$2d$ term by $(\lambda_0+\lambda_1+\lambda_2+\lambda_3)^{38-2d}$). Bisect edge $(\lambda_1, \lambda_2)$ twice on the left half (`[1, 2, [1, 2, -1, -1], -1]`) and verify all `10,660` exact integer homogeneous degree-38 monomial coefficients on each of the `3` sub-simplices (`31,980` total) are $\le -1$.
5. **Chart 1 Exterior Negativity ($z_0 \ge \frac{16}{9}$, $0 \le z_2 \le z_1 \le z_0$):** Clear denominators by $s_{\mathrm{den}}^{2D} = 9^{38}$ on $t^{38} D_Q P(2s/t, 2s u_1/t, 2s u_1 u_2/t)$, convert to the degree-19 tensor Bernstein basis on $[0,1]^3$ (either in exact `Fraction` checking every leaf coefficient `< 0`, or cleared to pure integers by multiplying each axis by $\operatorname{lcm}_{0 \le i \le 19} \binom{19}{i} = 11{,}639{,}628$ and checking every leaf coefficient $\le -1$), walk `chart1_tree` via exact integer de Casteljau midpoint subdivision, verify total leaf volume equals $1$ (`1,851` leaves), and confirm every leaf coefficient is strictly negative.

## 5. Cross-Check With Unmodified Upstream Verifier & Lean 4 Footprint

- **Optional cross-check with Nakul Tiruviluamala's unmodified `[Tir2026-102f]` verifier (~53 s; runs all 15/15 negative controls unconditionally; fetched directly from upstream pinned commit `2c23ad9` and NOT bundled here):**
  ```bash
  curl -fsSL https://raw.githubusercontent.com/theslyprofessor/opt-certs-2026-12/2c23ad9e8aaf3cea253842fe8b0950d6d6e2f8d3/C_102f_ub_v1/verify_102f.py -o /tmp/verify_102f.py
  echo "067f16311ec87699c6cf3afd848f3a6b3e981df7a1fc179ec5e7f95df16d6226  /tmp/verify_102f.py" | sha256sum -c -
  python3 -B -O -W error /tmp/verify_102f.py certificate/cert_102f_D19_s8_9.json
  ```
- **Lean 4.36.0 kernel replay (Mathlib `v4.36.0`):**
  ```bash
  lake --wfail build
  lake build Challenge
  lake env lean AxiomAudit.lean
  lake env leanchecker --fresh -v Solution
  ```
  Local measured footprint (Ryzen 7 3800X, 31.9 GiB RAM, Windows 10, `leanprover/lean4:v4.36.0`): see `README.md` for final post-edit build and `leanchecker --fresh` timings and peak RSS.
