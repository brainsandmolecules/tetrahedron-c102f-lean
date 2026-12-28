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
# Tet.CheckGram8

Kronecker equality certificates (`evalGramScaledInt W_KRON b c = evalQHInt W_KRON b c`)
for chunk 8/8 (5 `(b, c)` pairs).
Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

def W_KRON_8 : Nat := 1427247692705959881058285969449495136382746624

set_option maxHeartbeats 2000000 in
theorem chk_gram_7_4 : snatEq (evalGramScaledInt W_KRON_8 7 4) (evalQHInt W_KRON_8 7 4) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_5_5 : snatEq (evalGramScaledInt W_KRON_8 5 5) (evalQHInt W_KRON_8 5 5) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_6_5 : snatEq (evalGramScaledInt W_KRON_8 6 5) (evalQHInt W_KRON_8 6 5) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_7_5 : snatEq (evalGramScaledInt W_KRON_8 7 5) (evalQHInt W_KRON_8 7 5) = true := rfl
set_option maxHeartbeats 2000000 in
theorem chk_gram_6_6 : snatEq (evalGramScaledInt W_KRON_8 6 6) (evalQHInt W_KRON_8 6 6) = true := rfl

end Tet
