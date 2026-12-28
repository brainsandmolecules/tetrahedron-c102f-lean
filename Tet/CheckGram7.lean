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
# Tet.CheckGram7

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 7/8 (5 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

def W_KRON_7 : Nat := 1427247692705959881058285969449495136382746624

set_option maxHeartbeats 2000000 in
theorem chk_gram_7_3 : snatEq (evalGramScaledInt W_KRON_7 7 3) (evalQHInt W_KRON_7 7 3) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_8_3 : snatEq (evalGramScaledInt W_KRON_7 8 3) (evalQHInt W_KRON_7 8 3) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_4_4 : snatEq (evalGramScaledInt W_KRON_7 4 4) (evalQHInt W_KRON_7 4 4) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_5_4 : snatEq (evalGramScaledInt W_KRON_7 5 4) (evalQHInt W_KRON_7 5 4) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_6_4 : snatEq (evalGramScaledInt W_KRON_7 6 4) (evalQHInt W_KRON_7 6 4) = true := rfl

end Tet
