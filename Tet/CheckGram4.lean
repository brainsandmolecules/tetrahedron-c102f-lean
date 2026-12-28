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
# Tet.CheckGram4

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 4/8 (5 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

def W_KRON_4 : Nat := 1427247692705959881058285969449495136382746624

set_option maxHeartbeats 2000000 in
theorem chk_gram_6_1 : snatEq (evalGramScaledInt W_KRON_4 6 1) (evalQHInt W_KRON_4 6 1) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_7_1 : snatEq (evalGramScaledInt W_KRON_4 7 1) (evalQHInt W_KRON_4 7 1) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_8_1 : snatEq (evalGramScaledInt W_KRON_4 8 1) (evalQHInt W_KRON_4 8 1) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_9_1 : snatEq (evalGramScaledInt W_KRON_4 9 1) (evalQHInt W_KRON_4 9 1) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_2_2 : snatEq (evalGramScaledInt W_KRON_4 2 2) (evalQHInt W_KRON_4 2 2) = true := rfl

end Tet
