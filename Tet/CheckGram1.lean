/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Tet.CholeskyNat
public import Tet.GramW
public import Tet.WitnessData

/-!
# Tet.CheckGram1

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 1/8 (5 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

def W_KRON_1 : Nat := 1427247692705959881058285969449495136382746624

set_option maxHeartbeats 2000000 in
theorem chk_gram_0_0 : snatEq (evalGramScaledInt W_KRON_1 0 0) (evalQHInt W_KRON_1 0 0) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_1_0 : snatEq (evalGramScaledInt W_KRON_1 1 0) (evalQHInt W_KRON_1 1 0) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_2_0 : snatEq (evalGramScaledInt W_KRON_1 2 0) (evalQHInt W_KRON_1 2 0) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_3_0 : snatEq (evalGramScaledInt W_KRON_1 3 0) (evalQHInt W_KRON_1 3 0) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_4_0 : snatEq (evalGramScaledInt W_KRON_1 4 0) (evalQHInt W_KRON_1 4 0) = true := rfl

end Tet
