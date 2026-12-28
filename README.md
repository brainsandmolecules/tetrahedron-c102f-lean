# `tetrahedron-c102f-lean`: Cohn–Elkies Degree-38 (`s = 8/9`) Upper Bound for $\delta_T(T) \le 367354766 / 1000000000$

Self-contained Lean 4.36.0 (Mathlib `v4.36.0`) formalization proving `Tet.upper_bound` and `Tet.tet_beats_prior_records` in [`Solution.lean`](Solution.lean) for the 3D translative packing density $\delta_T(T)$ of the regular tetrahedron $T = \operatorname{conv}\{(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\} \subset \mathbb{R}^3$:

- **`Tet.upper_bound`**:
  $$\delta_T(T) \le \frac{367354766}{1000000000} = \frac{183677383}{500000000} = 0.367354766$$
  for arbitrary translative packings $X \subseteq \mathbb{R}^3$ (permitting boundary contact and making no periodicity, discreteness, countability, or measurability assumption on $X$). By the difference-body identity $\delta_T(K_{\mathrm{co}}) = \frac{5}{2} \delta_T(T)$, this also implies $\delta_T(K_{\mathrm{co}}) \le \frac{183677383}{200000000} = 0.918386915$ for regular cuboctahedra (within $1.96 \times 10^{-5}$ of the lattice density $45/49$).
- **`Tet.tet_beats_prior_records`**: strictly improves all prior bounds toward the conjectured optimal density $18/49 \approx 0.3673469388$:
  - `[Ye2026-102f]` (`0.367376227845*`): improved by $-2.1461845 \times 10^{-5}$ (**closing `73.28%`** of its remaining gap to $18/49$),
  - `[Kamieth2026-102f]` (`v1.0.0`, `0.367384240*`, `s = 21/20`): improved by $-2.9474 \times 10^{-5}$ (**closing `79.02%`** of v1's remaining gap),
  - `[Col2026-102f]` (`0.367393107*`): improved by $-3.8341 \times 10^{-5}$ (`83.05%`),
  - `[Tir2026-102f]` (`0.367419733*`): improved by $-6.4967 \times 10^{-5}$ (`89.25%`),
  - `[Hou2026-102f]` (`0.367565074`, `PALOMAR-2026-12-22-000166` v1): improved by $-2.10308 \times 10^{-4}$ (**closing `96.41%`** of its gap to $18/49$),
  - Alexander Pütz (2016, `0.368333384`): improved by $-9.78618 \times 10^{-4}$ (`99.21%`),
  - Dostert, Guzmán, de Oliveira Filho, and Vallentin (*DCG* 58, 2017, `0.374568355`): improved by $-7.213589 \times 10^{-3}$ (**closing `99.89%`** of its gap to $18/49$).

The underlying exact integer SDP certificate (`certificate/cert_102f_D19_s8_9.json`) achieves an exact rational upper bound with 12-decimal ceiling `0.367354765890`.

## Proof Architecture & Attribution

This repository **extends** Anders Houlberg's Palomar-verified degree $D = 15$ ($2D = 30$) Lean 4.36.0 formalization [`joangorting/ainders-tetrahedron-translative-palomar`](https://github.com/joangorting/ainders-tetrahedron-translative-palomar/tree/ddef4fb033bf03bdf1c40950f9eba33886c5857e) (`[Hou2026-102f]`, `PALOMAR-2026-12-22-000166` v1, commit `ddef4fb033bf03bdf1c40950f9eba33886c5857e`, licensed under CC-BY-NC-SA-4.0), reusing its analytic Cohn–Elkies chain (`Tet.Defs`, `Tet.CholeskyNat`, `Tet.HermiteFourier`, `Tet.CohnElkies`, `Tet.Geometry`, `Tet.PolyInterp`, `Tet.BernsteinNat`, `Tet.BernsteinTree`, `Tet.Kronecker`), adapting `Tet.PackingBound` to the primal-dual self-balanced Groemer–Hoylman Gaussian scale $s = 8/9$ ($\alpha = 64/81$, introduced for Constant `102f` at degree 30 by Theo Coleman in `[Col2026-102f]`), and generalizing `Tet.GramCore`, `Tet.BernBridge`, and `Tet.Chart2Core` to degree $D = 19$ ($2D = 38$) with an exact 2-split Chart 2 simplex verifier under CC-BY-NC-SA-4.0:

- **Degree-38 $B_3$-Invariant Witness ($s = 8/9$)**: `644` Gram rows across all 10 $B_3$ irreducible representations (`A1g`: 53, `A2g`: 23, `Eg`: 72, `A1u`: 41, `A2u`: 16, `Eu`: 54, `T1u`: 125, `T2u`: 95, `T2g`: 95, `T1g`: 70) and `314` even-Hermite orbits (`D_Q = 2^{147}`, `S_W = 2^{50}`).
- **Exact Integer PSD Certification (`Tet/CertW1..7.lean`)**: Scaled integer Cholesky ($S = 2^{44}$, $S^2 = 2^{88}$) with exact residual diagonal dominance ($E_{ii} \ge \sum_{j \ne i} |E_{ij}|$) proving $W_\rho \succeq 0$ for all 10 blocks.
- **Exact Polynomial Identities (`Tet/CheckGram1..8.lean`, `Tet/PolyIdentities.lean`)**: `40` Kronecker-packed Gram evaluations ($W = 2^{150}$) and `40` Hermite-to-monomial evaluations ($W = 2^{140}$) certifying $Q_{\mathrm{Gram}} \equiv Q_{\mathrm{Hermite}}$ and $P_{\mathrm{Hermite}} \equiv P_{\mathrm{monom}}$ via simplicial Lagrange interpolation on all `314` sorted integer nodes.
- **Exact Exterior Negativity**:
  - **Chart 1 (`Tet/BernBridge.lean`, `Tet/CertExt1*.lean`, $y_0 \ge 16/9$)**: Checkpointed degree-19 exact-`Nat` `2D-simplex × 1D-interval` ($\Delta_2 \times [0, 1]$) triangular-radial Bernstein subdivision tree (`295` checkpoints across `25` grid shards, `663` leaves across `16` worker shards, `BIAS1 = 2^{68}`), all coefficients strictly negative. (The companion JSON certificate `certificate/cert_102f_D19_s8_9.json` independently certifies the exact same polynomial $P$ on Chart 1 via a `[0, 1]^3` tensor Bernstein tree with `1,851` leaves, `1,850` splits, max depth `26`.)
  - **Chart 2 (`Tet/Chart2Core.lean`, `Tet/CertExt2*.lean`, $0 \le y_2 \le y_1 \le y_0 < 16/9$, $y_0+y_1+y_2 \ge 32/9$)**: Exact 2-split 3D-simplex negativity certificate over the $(\lambda_1, \lambda_2)$ edge ($2\lambda_2 \le \lambda_1$, $\lambda_2 \le \lambda_1 \le 2\lambda_2$, and $\lambda_1 \le \lambda_2$; `10,660` degree-38 coefficients on each of the `3` sub-simplices, `31,980` total, all $\le -1$).

See [`REPLAY_SPEC.md`](REPLAY_SPEC.md) for the standalone clean-room JSON schema and exact zero-float verification equations so an independent replayer can verify `certificate/cert_102f_D19_s8_9.json` from scratch without reading any author verifier code.

## Scope, Axioms & Measured Footprint

- **Main theorems**: `Tet.upper_bound` and `Tet.tet_beats_prior_records` in [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) verbatim).
- **Toolchain**: `leanprover/lean4:v4.36.0` + `mathlib` `v4.36.0`.
- **Axioms** (enforced by `#guard_msgs` in [`AxiomAudit.lean`](AxiomAudit.lean)):
  ```text
  'Tet.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tet.tet_beats_prior_records' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`. The sole placeholder `sorry` stubs are the two challenge declarations in `Challenge.lean` (outside the `Solution.lean` import closure). Zero `native_decide`, `unsafe`, `partial`, or `extern` anywhere.
- **Measured local workstation footprint** (AMD Ryzen 7 3800X 8C/16T, 31.9 GiB RAM, Windows 10, `leanprover/lean4:v4.36.0`):
  - `lake --wfail build` (`Tet` + `Solution`, batched for 32 GiB RAM): `exit 0`, `0` warnings (`6,923.4s` / `1h 55m 23s` cumulative across batches).
  - `lake build Challenge`: `exit 0` (`2.8s`).
  - `lake env lean AxiomAudit.lean`: `exit 0` (`115.0s`).
  - `lake env leanchecker --fresh -v Solution`: `exit 0` (`9,671.8s` / `2h 41m 12s`, `10,973.2 MiB` / `10.72 GiB` peak working set).
  - Cross-check with Nakul Tiruviluamala's unmodified `[Tir2026-102f]` standalone zero-float Python 3 stdlib verifier (`verify_102f.py` @ `2c23ad9`, SHA-256 `067f16311ec87699c6cf3afd848f3a6b3e981df7a1fc179ec5e7f95df16d6226`, not bundled; runs all `15/15` planted-error negative controls unconditionally): `exit 0` (`52.7s`).
  - Repo footprint: `102` `.lean` files, max `1,961` physical lines/file (`Tet/GramW.lean`, `< 10,000`), `48.23 MiB` total payload (`< 500 MiB`, `16%` smaller than `v1.0.0`), LF-only.

### Key Pinned SHA-256 Digests

| File | SHA-256 |
|---|---|
| `certificate/cert_102f_D19_s8_9.json` | `50376c1ba2b4436ad1d42fd2a1650ce6a513a489c254593e887815519f67cf56` |
| `Solution.lean` | `ebfcaf127951791a71bfe4728cac0ee8c74b8ba04151ceeec50bdf10c9eac83a` |
| `Challenge.lean` | `6b519da26f6eb278e79d5a7f9ace07a11093125a1f4c5b411d414a3fad97d102` |
| `AxiomAudit.lean` | `fc4bd68073b244b6b491f2b0e46ae231e990fe5749f6ab7c2ce51f1d888ab612` |

Full checksums for all `113` payload files are listed in [`SHA256SUMS.txt`](SHA256SUMS.txt).

### Build and Verify

```bash
sha256sum -c SHA256SUMS.txt
lake --wfail build
lake build Challenge
lake env lean AxiomAudit.lean
lake env leanchecker --fresh -v Solution
# Optional cross-check with Nakul Tiruviluamala's unmodified [Tir2026-102f] verifier (not bundled):
curl -fsSL https://raw.githubusercontent.com/theslyprofessor/opt-certs-2026-12/2c23ad9e8aaf3cea253842fe8b0950d6d6e2f8d3/C_102f_ub_v1/verify_102f.py -o /tmp/verify_102f.py
echo "067f16311ec87699c6cf3afd848f3a6b3e981df7a1fc179ec5e7f95df16d6226  /tmp/verify_102f.py" | sha256sum -c -
python3 -B -O -W error /tmp/verify_102f.py certificate/cert_102f_D19_s8_9.json
```

## Prior Literature

- **Cohn, Elkies (2003)**, *New upper bounds on sphere packings I*, Ann. of Math. 157, 689–714, [`arXiv:math/0110009`](https://arxiv.org/abs/math/0110009).
- **Dostert, Guzmán, de Oliveira Filho, Vallentin (2017)**, *New upper bounds for the density of translative packings of three-dimensional convex bodies with tetrahedral symmetry*, Discrete Comput. Geom. 58, 449–481, [`arXiv:1510.02331`](https://arxiv.org/abs/1510.02331) (`0.374568355`).
- **Pütz (2016)**, University of Cologne (`0.368333384`).
- **Houlberg (2026)**, [`ainders-tetrahedron-translative-palomar`](https://github.com/joangorting/ainders-tetrahedron-translative-palomar/tree/ddef4fb033bf03bdf1c40950f9eba33886c5857e), Lean 4.36.0 formalization of $\delta_T(T) \le 367565074 / 1000000000 = 0.367565074$ (`[Hou2026-102f]`, `PALOMAR-2026-12-22-000166` v1, [`doi:10.5281/zenodo.25543641`](https://doi.org/10.5281/zenodo.25543641)).
- **Tiruviluamala (2026)**, `[Tir2026-102f]`, degree-34 ($D = 17, s = 1$) provisional upper bound `367419733 / 1000000000 = 0.367419733*`.
- **Coleman (2026)**, `[Col2026-102f]`, degree-30 ($D = 15, s = 8/9$) provisional upper bound `367393107 / 1000000000 = 0.367393107*`.
- **Kamieth (2026)**, `[Kamieth2026-102f]` (`v1.0.0`, [`doi:10.5281/zenodo.25687705`](https://doi.org/10.5281/zenodo.25687705)), degree-38 ($D = 19, s = 21/20$) Lean 4.36.0 upper bound `367384240 / 1000000000 = 0.367384240*`.
- **Ye (2026)**, `[Ye2026-102f]` ([`doi:10.5281/zenodo.25681417`](https://doi.org/10.5281/zenodo.25681417)), provisional upper bound `367376227845 / 10^{12} = 0.367376227845*`.
- **Optimization Problems Ledger**: [Constant 102f](https://teorth.github.io/optimizationproblems/constants/102f.html).

## AI Assistance Disclosure

Prepared by Felix Kamieth with AI assistance (Google DeepMind Antigravity / Gemini) for the degree-38 ($s = 8/9$) SDP witness synthesis (full-space NT-IPM with exact Bernstein cutting-plane harvesting and convex witness blending), exact integer certificate polishing, Lean 4.36.0 generalization to $s = 8/9$ with exact 2-split Chart 2 verification, clean-room documentation, and independent pre-submission red-team auditing. Every proof claim is mechanically verified end-to-end by Lean 4.36.0 (`lake --wfail build`, `lake build Challenge`, `AxiomAudit.lean`, `lake env leanchecker --fresh -v Solution`) and cross-checked against Nakul Tiruviluamala's unmodified `[Tir2026-102f]` standalone zero-float Python verifier (`15/15` negative controls rejected; not bundled).

## License

Adapted from Anders Houlberg's `ainders-tetrahedron-translative-palomar` (`Copyright (c) 2026 Anders Houlberg`) with independent degree $D = 19$ ($2D = 38$, $s = 8/9$) witness synthesis and exact 2-split Chart 2 formalization by Felix Kamieth (`Copyright (c) 2026 Felix Kamieth`). Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
