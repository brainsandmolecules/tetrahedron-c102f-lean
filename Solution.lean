/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Tet.Defs
import Tet.Main

/-!
# Solution: Upper Bound `δ_T(T) ≤ 367354766 / 1000000000` on the 3D Translative Packing Density of the Regular Tetrahedron

Exposes the exact `Challenge.lean` definitions (via `Tet.Defs`) and proves:
- `Tet.upper_bound : deltaT ≤ 367354766 / 1000000000`
- `Tet.tet_beats_prior_records`

Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

@[expose] public section

namespace Tet

open scoped ENNReal

/-- Main upper bound `δ_T(T) ≤ 367354766 / 1000000000`. -/
theorem upper_bound : deltaT ≤ (367354766 : ℝ≥0∞) / 1000000000 :=
  upper_bound_proof

/-- Combined upper bound strictly improving Ye (2026), Kamieth v1 (2026), Coleman (2026),
    Tir (2026), Houlberg (2026), Pütz (2016), and Dostert et al. (2017). -/
theorem tet_beats_prior_records :
    deltaT ≤ (367354766 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367376227845 : ℝ≥0∞) / 1000000000000 ∧
    deltaT < (367384240 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367393107 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367419733 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367565074 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (368333384 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (374568355 : ℝ≥0∞) / 1000000000 :=
  tet_beats_prior_records_proof

end Tet
