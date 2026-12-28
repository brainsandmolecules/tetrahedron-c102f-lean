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
# Tet.CheckGram5

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 5/8 (5 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

def W_KRON_5 : Nat := 1427247692705959881058285969449495136382746624

set_option maxHeartbeats 2000000 in
theorem chk_gram_3_2 : snatEq (evalGramScaledInt W_KRON_5 3 2) (evalQHInt W_KRON_5 3 2) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_4_2 : snatEq (evalGramScaledInt W_KRON_5 4 2) (evalQHInt W_KRON_5 4 2) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_5_2 : snatEq (evalGramScaledInt W_KRON_5 5 2) (evalQHInt W_KRON_5 5 2) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_6_2 : snatEq (evalGramScaledInt W_KRON_5 6 2) (evalQHInt W_KRON_5 6 2) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_7_2 : snatEq (evalGramScaledInt W_KRON_5 7 2) (evalQHInt W_KRON_5 7 2) = true := rfl

end Tet
