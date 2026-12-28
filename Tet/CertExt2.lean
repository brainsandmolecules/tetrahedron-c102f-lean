/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart2Core
public import Tet.CertExt2H1
public import Tet.CertExt2H2
public import Tet.CertExt2A
public import Tet.CertExt2B
public import Tet.CertExt2C
public import Tet.CertExt2D
public import Tet.CertExt2E
public import Tet.CertExt2F
public import Tet.CertExt2G
public import Tet.CertExt2H
public import Tet.CertExt2GAll
public import Tet.CertExt2SplitL1
public import Tet.CertExt2SplitR1
public import Tet.CertExt2SplitL2
public import Tet.CertExt2SplitR2
public import Tet.CertExt2SplitL3
public import Tet.CertExt2SplitR3
public import Tet.CertExt2SplitL4
public import Tet.CertExt2SplitR4

/-!
# Tet.CertExt2

Chart 2 exact 2-split 3D-simplex negativity certificate (`0 ≤ y2 ≤ y1 ≤ y0 < 16/9`,
`32/9 ≤ y0 + y1 + y2`, degree `2D = 38`, `s = 8/9`):
- Verifies all `10,660` degree-38 coefficients on each of the three `(λ1, λ2)` sub-simplices
  (`31,980` total: `LL`, `LR`, and `R`) are strictly negative (`≤ -1`).
- Zero rounding, zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

noncomputable def c2_M1 : Nat → List (List SNat)
  | 0 => c2_M1_0
  | 1 => c2_M1_1
  | 2 => c2_M1_2
  | 3 => c2_M1_3
  | 4 => c2_M1_4
  | 5 => c2_M1_5
  | 6 => c2_M1_6
  | 7 => c2_M1_7
  | 8 => c2_M1_8
  | 9 => c2_M1_9
  | 10 => c2_M1_10
  | 11 => c2_M1_11
  | 12 => c2_M1_12
  | 13 => c2_M1_13
  | 14 => c2_M1_14
  | 15 => c2_M1_15
  | 16 => c2_M1_16
  | 17 => c2_M1_17
  | 18 => c2_M1_18
  | 19 => c2_M1_19
  | 20 => c2_M1_20
  | 21 => c2_M1_21
  | 22 => c2_M1_22
  | 23 => c2_M1_23
  | 24 => c2_M1_24
  | 25 => c2_M1_25
  | 26 => c2_M1_26
  | 27 => c2_M1_27
  | 28 => c2_M1_28
  | 29 => c2_M1_29
  | 30 => c2_M1_30
  | 31 => c2_M1_31
  | 32 => c2_M1_32
  | 33 => c2_M1_33
  | 34 => c2_M1_34
  | 35 => c2_M1_35
  | 36 => c2_M1_36
  | 37 => c2_M1_37
  | 38 => c2_M1_38
  | _ => []

noncomputable def c2_M2 : Nat → List (List SNat)
  | 0 => c2_M2_0
  | 1 => c2_M2_1
  | 2 => c2_M2_2
  | 3 => c2_M2_3
  | 4 => c2_M2_4
  | 5 => c2_M2_5
  | 6 => c2_M2_6
  | 7 => c2_M2_7
  | 8 => c2_M2_8
  | 9 => c2_M2_9
  | 10 => c2_M2_10
  | 11 => c2_M2_11
  | 12 => c2_M2_12
  | 13 => c2_M2_13
  | 14 => c2_M2_14
  | 15 => c2_M2_15
  | 16 => c2_M2_16
  | 17 => c2_M2_17
  | 18 => c2_M2_18
  | 19 => c2_M2_19
  | 20 => c2_M2_20
  | 21 => c2_M2_21
  | 22 => c2_M2_22
  | 23 => c2_M2_23
  | 24 => c2_M2_24
  | 25 => c2_M2_25
  | 26 => c2_M2_26
  | 27 => c2_M2_27
  | 28 => c2_M2_28
  | 29 => c2_M2_29
  | 30 => c2_M2_30
  | 31 => c2_M2_31
  | 32 => c2_M2_32
  | 33 => c2_M2_33
  | 34 => c2_M2_34
  | 35 => c2_M2_35
  | 36 => c2_M2_36
  | 37 => c2_M2_37
  | 38 => c2_M2_38
  | _ => []

noncomputable def c2_M3 : Nat → List (List SNat)
  | 0 => c2_M3_0
  | 1 => c2_M3_1
  | 2 => c2_M3_2
  | 3 => c2_M3_3
  | 4 => c2_M3_4
  | 5 => c2_M3_5
  | 6 => c2_M3_6
  | 7 => c2_M3_7
  | 8 => c2_M3_8
  | 9 => c2_M3_9
  | 10 => c2_M3_10
  | 11 => c2_M3_11
  | 12 => c2_M3_12
  | 13 => c2_M3_13
  | 14 => c2_M3_14
  | 15 => c2_M3_15
  | 16 => c2_M3_16
  | 17 => c2_M3_17
  | 18 => c2_M3_18
  | 19 => c2_M3_19
  | 20 => c2_M3_20
  | 21 => c2_M3_21
  | 22 => c2_M3_22
  | 23 => c2_M3_23
  | 24 => c2_M3_24
  | 25 => c2_M3_25
  | 26 => c2_M3_26
  | 27 => c2_M3_27
  | 28 => c2_M3_28
  | 29 => c2_M3_29
  | 30 => c2_M3_30
  | 31 => c2_M3_31
  | 32 => c2_M3_32
  | 33 => c2_M3_33
  | 34 => c2_M3_34
  | 35 => c2_M3_35
  | 36 => c2_M3_36
  | 37 => c2_M3_37
  | 38 => c2_M3_38
  | _ => []

noncomputable def c2_M4a : Nat → List (List SNat)
  | 0 => c2_M4a_0
  | 1 => c2_M4a_1
  | 2 => c2_M4a_2
  | 3 => c2_M4a_3
  | 4 => c2_M4a_4
  | 5 => c2_M4a_5
  | 6 => c2_M4a_6
  | 7 => c2_M4a_7
  | 8 => c2_M4a_8
  | 9 => c2_M4a_9
  | 10 => c2_M4a_10
  | 11 => c2_M4a_11
  | 12 => c2_M4a_12
  | 13 => c2_M4a_13
  | 14 => c2_M4a_14
  | 15 => c2_M4a_15
  | 16 => c2_M4a_16
  | 17 => c2_M4a_17
  | 18 => c2_M4a_18
  | 19 => c2_M4a_19
  | 20 => c2_M4a_20
  | 21 => c2_M4a_21
  | 22 => c2_M4a_22
  | 23 => c2_M4a_23
  | 24 => c2_M4a_24
  | 25 => c2_M4a_25
  | 26 => c2_M4a_26
  | 27 => c2_M4a_27
  | 28 => c2_M4a_28
  | 29 => c2_M4a_29
  | 30 => c2_M4a_30
  | 31 => c2_M4a_31
  | 32 => c2_M4a_32
  | 33 => c2_M4a_33
  | 34 => c2_M4a_34
  | 35 => c2_M4a_35
  | 36 => c2_M4a_36
  | 37 => c2_M4a_37
  | 38 => c2_M4a_38
  | _ => []


private theorem c2_hH : ∀ d ∈ Finset.range 20, checkHSlice d (c2_H.getD d []) = true := by
  intro d hd
  have hd' : d < 20 := Finset.mem_range.mp hd
  match d with
  | 0 => simpa [c2_H] using c2_chkH_0
  | 1 => simpa [c2_H] using c2_chkH_1
  | 2 => simpa [c2_H] using c2_chkH_2
  | 3 => simpa [c2_H] using c2_chkH_3
  | 4 => simpa [c2_H] using c2_chkH_4
  | 5 => simpa [c2_H] using c2_chkH_5
  | 6 => simpa [c2_H] using c2_chkH_6
  | 7 => simpa [c2_H] using c2_chkH_7
  | 8 => simpa [c2_H] using c2_chkH_8
  | 9 => simpa [c2_H] using c2_chkH_9
  | 10 => simpa [c2_H] using c2_chkH_10
  | 11 => simpa [c2_H] using c2_chkH_11
  | 12 => simpa [c2_H] using c2_chkH_12
  | 13 => simpa [c2_H] using c2_chkH_13
  | 14 => simpa [c2_H] using c2_chkH_14
  | 15 => simpa [c2_H] using c2_chkH_15
  | 16 => simpa [c2_H] using c2_chkH_16
  | 17 => simpa [c2_H] using c2_chkH_17
  | 18 => simpa [c2_H] using c2_chkH_18
  | 19 => simpa [c2_H] using c2_chkH_19
  | d + 20 => omega

private theorem c2_hM1 : ∀ m ∈ Finset.range 39, checkM1Slice c2_H m (c2_M1 m) = true := by
  intro m hm
  have hm' : m < 39 := Finset.mem_range.mp hm
  match m with
  | 0 => exact c2_chkM1_0
  | 1 => exact c2_chkM1_1
  | 2 => exact c2_chkM1_2
  | 3 => exact c2_chkM1_3
  | 4 => exact c2_chkM1_4
  | 5 => exact c2_chkM1_5
  | 6 => exact c2_chkM1_6
  | 7 => exact c2_chkM1_7
  | 8 => exact c2_chkM1_8
  | 9 => exact c2_chkM1_9
  | 10 => exact c2_chkM1_10
  | 11 => exact c2_chkM1_11
  | 12 => exact c2_chkM1_12
  | 13 => exact c2_chkM1_13
  | 14 => exact c2_chkM1_14
  | 15 => exact c2_chkM1_15
  | 16 => exact c2_chkM1_16
  | 17 => exact c2_chkM1_17
  | 18 => exact c2_chkM1_18
  | 19 => exact c2_chkM1_19
  | 20 => exact c2_chkM1_20
  | 21 => exact c2_chkM1_21
  | 22 => exact c2_chkM1_22
  | 23 => exact c2_chkM1_23
  | 24 => exact c2_chkM1_24
  | 25 => exact c2_chkM1_25
  | 26 => exact c2_chkM1_26
  | 27 => exact c2_chkM1_27
  | 28 => exact c2_chkM1_28
  | 29 => exact c2_chkM1_29
  | 30 => exact c2_chkM1_30
  | 31 => exact c2_chkM1_31
  | 32 => exact c2_chkM1_32
  | 33 => exact c2_chkM1_33
  | 34 => exact c2_chkM1_34
  | 35 => exact c2_chkM1_35
  | 36 => exact c2_chkM1_36
  | 37 => exact c2_chkM1_37
  | 38 => exact c2_chkM1_38
  | m + 39 => omega

private theorem c2_hM2 : ∀ m ∈ Finset.range 39, checkM1toM2 (38 - m) (c2_M1 m) (c2_M2 m) = true := by
  intro m hm
  have hm' : m < 39 := Finset.mem_range.mp hm
  match m with
  | 0 => exact c2_chkM2_0
  | 1 => exact c2_chkM2_1
  | 2 => exact c2_chkM2_2
  | 3 => exact c2_chkM2_3
  | 4 => exact c2_chkM2_4
  | 5 => exact c2_chkM2_5
  | 6 => exact c2_chkM2_6
  | 7 => exact c2_chkM2_7
  | 8 => exact c2_chkM2_8
  | 9 => exact c2_chkM2_9
  | 10 => exact c2_chkM2_10
  | 11 => exact c2_chkM2_11
  | 12 => exact c2_chkM2_12
  | 13 => exact c2_chkM2_13
  | 14 => exact c2_chkM2_14
  | 15 => exact c2_chkM2_15
  | 16 => exact c2_chkM2_16
  | 17 => exact c2_chkM2_17
  | 18 => exact c2_chkM2_18
  | 19 => exact c2_chkM2_19
  | 20 => exact c2_chkM2_20
  | 21 => exact c2_chkM2_21
  | 22 => exact c2_chkM2_22
  | 23 => exact c2_chkM2_23
  | 24 => exact c2_chkM2_24
  | 25 => exact c2_chkM2_25
  | 26 => exact c2_chkM2_26
  | 27 => exact c2_chkM2_27
  | 28 => exact c2_chkM2_28
  | 29 => exact c2_chkM2_29
  | 30 => exact c2_chkM2_30
  | 31 => exact c2_chkM2_31
  | 32 => exact c2_chkM2_32
  | 33 => exact c2_chkM2_33
  | 34 => exact c2_chkM2_34
  | 35 => exact c2_chkM2_35
  | 36 => exact c2_chkM2_36
  | 37 => exact c2_chkM2_37
  | 38 => exact c2_chkM2_38
  | m + 39 => omega

private theorem c2_hM3 : ∀ m ∈ Finset.range 39, checkM2toM3 (38 - m) (c2_M2 m) (c2_M3 m) = true := by
  intro m hm
  have hm' : m < 39 := Finset.mem_range.mp hm
  match m with
  | 0 => exact c2_chkM3_0
  | 1 => exact c2_chkM3_1
  | 2 => exact c2_chkM3_2
  | 3 => exact c2_chkM3_3
  | 4 => exact c2_chkM3_4
  | 5 => exact c2_chkM3_5
  | 6 => exact c2_chkM3_6
  | 7 => exact c2_chkM3_7
  | 8 => exact c2_chkM3_8
  | 9 => exact c2_chkM3_9
  | 10 => exact c2_chkM3_10
  | 11 => exact c2_chkM3_11
  | 12 => exact c2_chkM3_12
  | 13 => exact c2_chkM3_13
  | 14 => exact c2_chkM3_14
  | 15 => exact c2_chkM3_15
  | 16 => exact c2_chkM3_16
  | 17 => exact c2_chkM3_17
  | 18 => exact c2_chkM3_18
  | 19 => exact c2_chkM3_19
  | 20 => exact c2_chkM3_20
  | 21 => exact c2_chkM3_21
  | 22 => exact c2_chkM3_22
  | 23 => exact c2_chkM3_23
  | 24 => exact c2_chkM3_24
  | 25 => exact c2_chkM3_25
  | 26 => exact c2_chkM3_26
  | 27 => exact c2_chkM3_27
  | 28 => exact c2_chkM3_28
  | 29 => exact c2_chkM3_29
  | 30 => exact c2_chkM3_30
  | 31 => exact c2_chkM3_31
  | 32 => exact c2_chkM3_32
  | 33 => exact c2_chkM3_33
  | 34 => exact c2_chkM3_34
  | 35 => exact c2_chkM3_35
  | 36 => exact c2_chkM3_36
  | 37 => exact c2_chkM3_37
  | 38 => exact c2_chkM3_38
  | m + 39 => omega

private theorem c2_hM4 : ∀ m ∈ Finset.range 39, checkM3toM4a (38 - m) (c2_M3 m) (c2_M4a m) = true := by
  intro m hm
  have hm' : m < 39 := Finset.mem_range.mp hm
  match m with
  | 0 => exact c2_chkM4_0
  | 1 => exact c2_chkM4_1
  | 2 => exact c2_chkM4_2
  | 3 => exact c2_chkM4_3
  | 4 => exact c2_chkM4_4
  | 5 => exact c2_chkM4_5
  | 6 => exact c2_chkM4_6
  | 7 => exact c2_chkM4_7
  | 8 => exact c2_chkM4_8
  | 9 => exact c2_chkM4_9
  | 10 => exact c2_chkM4_10
  | 11 => exact c2_chkM4_11
  | 12 => exact c2_chkM4_12
  | 13 => exact c2_chkM4_13
  | 14 => exact c2_chkM4_14
  | 15 => exact c2_chkM4_15
  | 16 => exact c2_chkM4_16
  | 17 => exact c2_chkM4_17
  | 18 => exact c2_chkM4_18
  | 19 => exact c2_chkM4_19
  | 20 => exact c2_chkM4_20
  | 21 => exact c2_chkM4_21
  | 22 => exact c2_chkM4_22
  | 23 => exact c2_chkM4_23
  | 24 => exact c2_chkM4_24
  | 25 => exact c2_chkM4_25
  | 26 => exact c2_chkM4_26
  | 27 => exact c2_chkM4_27
  | 28 => exact c2_chkM4_28
  | 29 => exact c2_chkM4_29
  | 30 => exact c2_chkM4_30
  | 31 => exact c2_chkM4_31
  | 32 => exact c2_chkM4_32
  | 33 => exact c2_chkM4_33
  | 34 => exact c2_chkM4_34
  | 35 => exact c2_chkM4_35
  | 36 => exact c2_chkM4_36
  | 37 => exact c2_chkM4_37
  | 38 => exact c2_chkM4_38
  | m + 39 => omega

private theorem c2_hG : ∀ m ∈ Finset.range 39, checkM4atoG (38 - m) (c2_M4a m) (c2_G.getD m []) = true := by
  intro m hm
  have hm' : m < 39 := Finset.mem_range.mp hm
  match m with
  | 0 => simpa [c2_G, c2_M4a] using c2_chkG_0
  | 1 => simpa [c2_G, c2_M4a] using c2_chkG_1
  | 2 => simpa [c2_G, c2_M4a] using c2_chkG_2
  | 3 => simpa [c2_G, c2_M4a] using c2_chkG_3
  | 4 => simpa [c2_G, c2_M4a] using c2_chkG_4
  | 5 => simpa [c2_G, c2_M4a] using c2_chkG_5
  | 6 => simpa [c2_G, c2_M4a] using c2_chkG_6
  | 7 => simpa [c2_G, c2_M4a] using c2_chkG_7
  | 8 => simpa [c2_G, c2_M4a] using c2_chkG_8
  | 9 => simpa [c2_G, c2_M4a] using c2_chkG_9
  | 10 => simpa [c2_G, c2_M4a] using c2_chkG_10
  | 11 => simpa [c2_G, c2_M4a] using c2_chkG_11
  | 12 => simpa [c2_G, c2_M4a] using c2_chkG_12
  | 13 => simpa [c2_G, c2_M4a] using c2_chkG_13
  | 14 => simpa [c2_G, c2_M4a] using c2_chkG_14
  | 15 => simpa [c2_G, c2_M4a] using c2_chkG_15
  | 16 => simpa [c2_G, c2_M4a] using c2_chkG_16
  | 17 => simpa [c2_G, c2_M4a] using c2_chkG_17
  | 18 => simpa [c2_G, c2_M4a] using c2_chkG_18
  | 19 => simpa [c2_G, c2_M4a] using c2_chkG_19
  | 20 => simpa [c2_G, c2_M4a] using c2_chkG_20
  | 21 => simpa [c2_G, c2_M4a] using c2_chkG_21
  | 22 => simpa [c2_G, c2_M4a] using c2_chkG_22
  | 23 => simpa [c2_G, c2_M4a] using c2_chkG_23
  | 24 => simpa [c2_G, c2_M4a] using c2_chkG_24
  | 25 => simpa [c2_G, c2_M4a] using c2_chkG_25
  | 26 => simpa [c2_G, c2_M4a] using c2_chkG_26
  | 27 => simpa [c2_G, c2_M4a] using c2_chkG_27
  | 28 => simpa [c2_G, c2_M4a] using c2_chkG_28
  | 29 => simpa [c2_G, c2_M4a] using c2_chkG_29
  | 30 => simpa [c2_G, c2_M4a] using c2_chkG_30
  | 31 => simpa [c2_G, c2_M4a] using c2_chkG_31
  | 32 => simpa [c2_G, c2_M4a] using c2_chkG_32
  | 33 => simpa [c2_G, c2_M4a] using c2_chkG_33
  | 34 => simpa [c2_G, c2_M4a] using c2_chkG_34
  | 35 => simpa [c2_G, c2_M4a] using c2_chkG_35
  | 36 => simpa [c2_G, c2_M4a] using c2_chkG_36
  | 37 => simpa [c2_G, c2_M4a] using c2_chkG_37
  | 38 => simpa [c2_G, c2_M4a] using c2_chkG_38
  | m + 39 => omega

private theorem c2_hGL2 : ∀ k3 ∈ Finset.range 39, checkGsplitL2Slice c2_G k3 = true := by
  intro k3 hk3
  have hk3' : k3 < 39 := Finset.mem_range.mp hk3
  match k3 with
  | 0 => exact c2_chkGL_0
  | 1 => exact c2_chkGL_1
  | 2 => exact c2_chkGL_2
  | 3 => exact c2_chkGL_3
  | 4 => exact c2_chkGL_4
  | 5 => exact c2_chkGL_5
  | 6 => exact c2_chkGL_6
  | 7 => exact c2_chkGL_7
  | 8 => exact c2_chkGL_8
  | 9 => exact c2_chkGL_9
  | 10 => exact c2_chkGL_10
  | 11 => exact c2_chkGL_11
  | 12 => exact c2_chkGL_12
  | 13 => exact c2_chkGL_13
  | 14 => exact c2_chkGL_14
  | 15 => exact c2_chkGL_15
  | 16 => exact c2_chkGL_16
  | 17 => exact c2_chkGL_17
  | 18 => exact c2_chkGL_18
  | 19 => exact c2_chkGL_19
  | 20 => exact c2_chkGL_20
  | 21 => exact c2_chkGL_21
  | 22 => exact c2_chkGL_22
  | 23 => exact c2_chkGL_23
  | 24 => exact c2_chkGL_24
  | 25 => exact c2_chkGL_25
  | 26 => exact c2_chkGL_26
  | 27 => exact c2_chkGL_27
  | 28 => exact c2_chkGL_28
  | 29 => exact c2_chkGL_29
  | 30 => exact c2_chkGL_30
  | 31 => exact c2_chkGL_31
  | 32 => exact c2_chkGL_32
  | 33 => exact c2_chkGL_33
  | 34 => exact c2_chkGL_34
  | 35 => exact c2_chkGL_35
  | 36 => exact c2_chkGL_36
  | 37 => exact c2_chkGL_37
  | 38 => exact c2_chkGL_38
  | k3 + 39 => omega

private theorem c2_hGR : ∀ k3 ∈ Finset.range 39, checkGsplitRSlice c2_G k3 = true := by
  intro k3 hk3
  have hk3' : k3 < 39 := Finset.mem_range.mp hk3
  match k3 with
  | 0 => exact c2_chkGR_0
  | 1 => exact c2_chkGR_1
  | 2 => exact c2_chkGR_2
  | 3 => exact c2_chkGR_3
  | 4 => exact c2_chkGR_4
  | 5 => exact c2_chkGR_5
  | 6 => exact c2_chkGR_6
  | 7 => exact c2_chkGR_7
  | 8 => exact c2_chkGR_8
  | 9 => exact c2_chkGR_9
  | 10 => exact c2_chkGR_10
  | 11 => exact c2_chkGR_11
  | 12 => exact c2_chkGR_12
  | 13 => exact c2_chkGR_13
  | 14 => exact c2_chkGR_14
  | 15 => exact c2_chkGR_15
  | 16 => exact c2_chkGR_16
  | 17 => exact c2_chkGR_17
  | 18 => exact c2_chkGR_18
  | 19 => exact c2_chkGR_19
  | 20 => exact c2_chkGR_20
  | 21 => exact c2_chkGR_21
  | 22 => exact c2_chkGR_22
  | 23 => exact c2_chkGR_23
  | 24 => exact c2_chkGR_24
  | 25 => exact c2_chkGR_25
  | 26 => exact c2_chkGR_26
  | 27 => exact c2_chkGR_27
  | 28 => exact c2_chkGR_28
  | 29 => exact c2_chkGR_29
  | 30 => exact c2_chkGR_30
  | 31 => exact c2_chkGR_31
  | 32 => exact c2_chkGR_32
  | 33 => exact c2_chkGR_33
  | 34 => exact c2_chkGR_34
  | 35 => exact c2_chkGR_35
  | 36 => exact c2_chkGR_36
  | 37 => exact c2_chkGR_37
  | 38 => exact c2_chkGR_38
  | k3 + 39 => omega

/-- Chart 2 exact negativity theorem:
    `0 ≤ y2 ≤ y1 ≤ y0 < 16/9` and `32/9 ≤ y0 + y1 + y2` implies `P_monom_scaled y0 y1 y2 < 0`. -/
theorem chart2_neg {y0 y1 y2 : ℝ} (hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hbelow : y0 < (16 : ℝ) / 9) (hsum : (32 : ℝ) / 9 ≤ y0 + y1 + y2) :
    P_monom_scaled y0 y1 y2 < 0 :=
  chart2_neg_of_simplex_2split_cert c2_H rfl c2_hH c2_M1 c2_M2 c2_M3 c2_M4a c2_G rfl
    c2_hM1 c2_hM2 c2_hM3 c2_hM4 c2_hG c2_hGL2 c2_hGR hy2 hy12 hy01 (le_of_lt hbelow) hsum

end Tet
