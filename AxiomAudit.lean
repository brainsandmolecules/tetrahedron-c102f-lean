/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

import Solution

/-!
# Axiom Audit

Enforces that `Tet.upper_bound` and `Tet.tet_beats_prior_records` depend solely on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorryAx` and zero `Lean.ofReduceBool` / `native_decide`.
-/

/--
info: 'Tet.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tet.upper_bound

/--
info: 'Tet.tet_beats_prior_records' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tet.tet_beats_prior_records
