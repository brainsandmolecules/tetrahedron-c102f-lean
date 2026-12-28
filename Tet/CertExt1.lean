/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Tet.BernsteinTree
public import Tet.BernBridge
public import Tet.WitnessData
public import Tet.CertExt1Lvls1
public import Tet.CertExt1Lvls2
public import Tet.CertExt1Lvls3
public import Tet.CertExt1Lvls4
public import Tet.CertExt1Grids1
public import Tet.CertExt1Grids2
public import Tet.CertExt1Grids3
public import Tet.CertExt1Grids4
public import Tet.CertExt1Grids5
public import Tet.CertExt1Grids6
public import Tet.CertExt1Grids7
public import Tet.CertExt1Grids8
public import Tet.CertExt1Grids9
public import Tet.CertExt1Grids10
public import Tet.CertExt1Grids11
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids19
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25
public import Tet.CertExt1W1
public import Tet.CertExt1W2
public import Tet.CertExt1W3
public import Tet.CertExt1W4
public import Tet.CertExt1W5
public import Tet.CertExt1W6
public import Tet.CertExt1W7
public import Tet.CertExt1W8
public import Tet.CertExt1W9
public import Tet.CertExt1W10
public import Tet.CertExt1W11
public import Tet.CertExt1W12
public import Tet.CertExt1W13
public import Tet.CertExt1W14
public import Tet.CertExt1W15
public import Tet.CertExt1W16

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tet.CertExt1

Chart 1 exact exterior negativity certificate (`y0 ≥ y1 ≥ y2 ≥ 0`, `y0 ≥ 16/9`, degree 19, `s = 8/9`):
- Degree-19 homogeneous Bernstein grid with 295 checkpointed exact biased-`Nat` nodes
- Proves **`chart1_neg`**: `0 ≤ y2 → y2 ≤ y1 → y1 ≤ y0 → 16/9 ≤ y0 → P_monom_scaled y0 y1 y2 < 0`.

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

def S1_NUM : Nat := 128
def S1_DEN : Nat := 18675305106617243421349247086113564878988049182775054086359637844

noncomputable def levelsChart1Lit : List (List (List SNat)) := [c1_lvl_0, c1_lvl_1, c1_lvl_2, c1_lvl_3, c1_lvl_4, c1_lvl_5, c1_lvl_6, c1_lvl_7, c1_lvl_8, c1_lvl_9, c1_lvl_10, c1_lvl_11, c1_lvl_12, c1_lvl_13, c1_lvl_14, c1_lvl_15, c1_lvl_16, c1_lvl_17, c1_lvl_18, c1_lvl_19]

set_option maxHeartbeats 2000000 in
private theorem upper_chart1_0 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 0 5 levelsChart1Lit c1_g294 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem upper_chart1_1 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 5 10 levelsChart1Lit c1_g294 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem upper_chart1_2 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 10 15 levelsChart1Lit c1_g294 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem upper_chart1_3 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 15 20 levelsChart1Lit c1_g294 = true := rfl

private theorem c1_neg_3 : GridNeg 19 BIAS1 c1_g3 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g3 c1_g3_r1 c1_r1_3
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g3_r1 c1_g1 c1_g2 (checkGridWF_sound 19 c1_g3_r1 c1_wf_3_r1) c1_sp_3 c1_neg_1 c1_neg_2)
private theorem c1_neg_4 : GridNeg 19 BIAS1 c1_g4 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g4 c1_g4_r1 c1_r1_4
    (gridNeg_of_rot_eq 19 BIAS1 c1_g4_r1 c1_g4_r2 c1_r2_4
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g4_r2 c1_g0 c1_g3 (checkGridWF_sound 19 c1_g4_r2 c1_wf_4_r2) c1_sp_4 c1_neg_0 c1_neg_3))
private theorem c1_neg_7 : GridNeg 19 BIAS1 c1_g7 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g7 c1_g5 c1_g6 (checkGridWF_sound 19 c1_g7 c1_wf_7) c1_sp_7 c1_neg_5 c1_neg_6
private theorem c1_neg_10 : GridNeg 19 BIAS1 c1_g10 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g10 c1_g8 c1_g9 (checkGridWF_sound 19 c1_g10 c1_wf_10) c1_sp_10 c1_neg_8 c1_neg_9
private theorem c1_neg_12 : GridNeg 19 BIAS1 c1_g12 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g12 c1_g12_r1 c1_r1_12
    (gridNeg_of_rot_eq 19 BIAS1 c1_g12_r1 c1_g12_r2 c1_r2_12
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g12_r2 c1_g10 c1_g11 (checkGridWF_sound 19 c1_g12_r2 c1_wf_12_r2) c1_sp_12 c1_neg_10 c1_neg_11))
private theorem c1_neg_15 : GridNeg 19 BIAS1 c1_g15 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g15 c1_g15_r1 c1_r1_15
    (gridNeg_of_rot_eq 19 BIAS1 c1_g15_r1 c1_g15_r2 c1_r2_15
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g15_r2 c1_g13 c1_g14 (checkGridWF_sound 19 c1_g15_r2 c1_wf_15_r2) c1_sp_15 c1_neg_13 c1_neg_14))
private theorem c1_neg_17 : GridNeg 19 BIAS1 c1_g17 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g17 c1_g15 c1_g16 (checkGridWF_sound 19 c1_g17 c1_wf_17) c1_sp_17 c1_neg_15 c1_neg_16
private theorem c1_neg_18 : GridNeg 19 BIAS1 c1_g18 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g18 c1_g12 c1_g17 (checkGridWF_sound 19 c1_g18 c1_wf_18) c1_sp_18 c1_neg_12 c1_neg_17
private theorem c1_neg_21 : GridNeg 19 BIAS1 c1_g21 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g21 c1_g19 c1_g20 (checkGridWF_sound 19 c1_g21 c1_wf_21) c1_sp_21 c1_neg_19 c1_neg_20
private theorem c1_neg_25 : GridNeg 19 BIAS1 c1_g25 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g25 c1_g23 c1_g24 (checkGridWF_sound 19 c1_g25 c1_wf_25) c1_sp_25 c1_neg_23 c1_neg_24
private theorem c1_neg_27 : GridNeg 19 BIAS1 c1_g27 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g27 c1_g27_r1 c1_r1_27
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g27_r1 c1_g25 c1_g26 (checkGridWF_sound 19 c1_g27_r1 c1_wf_27_r1) c1_sp_27 c1_neg_25 c1_neg_26)
private theorem c1_neg_30 : GridNeg 19 BIAS1 c1_g30 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g30 c1_g30_r1 c1_r1_30
    (gridNeg_of_rot_eq 19 BIAS1 c1_g30_r1 c1_g30_r2 c1_r2_30
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g30_r2 c1_g28 c1_g29 (checkGridWF_sound 19 c1_g30_r2 c1_wf_30_r2) c1_sp_30 c1_neg_28 c1_neg_29))
private theorem c1_neg_32 : GridNeg 19 BIAS1 c1_g32 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g32 c1_g32_r1 c1_r1_32
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g32_r1 c1_g30 c1_g31 (checkGridWF_sound 19 c1_g32_r1 c1_wf_32_r1) c1_sp_32 c1_neg_30 c1_neg_31)
private theorem c1_neg_33 : GridNeg 19 BIAS1 c1_g33 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g33 c1_g27 c1_g32 (checkGridWF_sound 19 c1_g33 c1_wf_33) c1_sp_33 c1_neg_27 c1_neg_32
private theorem c1_neg_34 : GridNeg 19 BIAS1 c1_g34 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g34 c1_g22 c1_g33 (checkGridWF_sound 19 c1_g34 c1_wf_34) c1_sp_34 c1_neg_22 c1_neg_33
private theorem c1_neg_35 : GridNeg 19 BIAS1 c1_g35 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g35 c1_g21 c1_g34 (checkGridWF_sound 19 c1_g35 c1_wf_35) c1_sp_35 c1_neg_21 c1_neg_34
private theorem c1_neg_36 : GridNeg 19 BIAS1 c1_g36 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g36 c1_g36_r1 c1_r1_36
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g36_r1 c1_g18 c1_g35 (checkGridWF_sound 19 c1_g36_r1 c1_wf_36_r1) c1_sp_36 c1_neg_18 c1_neg_35)
private theorem c1_neg_37 : GridNeg 19 BIAS1 c1_g37 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g37 c1_g37_r1 c1_r1_37
    (gridNeg_of_rot_eq 19 BIAS1 c1_g37_r1 c1_g37_r2 c1_r2_37
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g37_r2 c1_g7 c1_g36 (checkGridWF_sound 19 c1_g37_r2 c1_wf_37_r2) c1_sp_37 c1_neg_7 c1_neg_36))
private theorem c1_neg_40 : GridNeg 19 BIAS1 c1_g40 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g40 c1_g40_r1 c1_r1_40
    (gridNeg_of_rot_eq 19 BIAS1 c1_g40_r1 c1_g40_r2 c1_r2_40
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g40_r2 c1_g38 c1_g39 (checkGridWF_sound 19 c1_g40_r2 c1_wf_40_r2) c1_sp_40 c1_neg_38 c1_neg_39))
private theorem c1_neg_44 : GridNeg 19 BIAS1 c1_g44 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g44 c1_g42 c1_g43 (checkGridWF_sound 19 c1_g44 c1_wf_44) c1_sp_44 c1_neg_42 c1_neg_43
private theorem c1_neg_46 : GridNeg 19 BIAS1 c1_g46 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g46 c1_g44 c1_g45 (checkGridWF_sound 19 c1_g46 c1_wf_46) c1_sp_46 c1_neg_44 c1_neg_45
private theorem c1_neg_48 : GridNeg 19 BIAS1 c1_g48 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g48 c1_g48_r1 c1_r1_48
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g48_r1 c1_g46 c1_g47 (checkGridWF_sound 19 c1_g48_r1 c1_wf_48_r1) c1_sp_48 c1_neg_46 c1_neg_47)
private theorem c1_neg_49 : GridNeg 19 BIAS1 c1_g49 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g49 c1_g49_r1 c1_r1_49
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g49_r1 c1_g41 c1_g48 (checkGridWF_sound 19 c1_g49_r1 c1_wf_49_r1) c1_sp_49 c1_neg_41 c1_neg_48)
private theorem c1_neg_50 : GridNeg 19 BIAS1 c1_g50 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g50 c1_g40 c1_g49 (checkGridWF_sound 19 c1_g50 c1_wf_50) c1_sp_50 c1_neg_40 c1_neg_49
private theorem c1_neg_51 : GridNeg 19 BIAS1 c1_g51 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g51 c1_g51_r1 c1_r1_51
    (gridNeg_of_rot_eq 19 BIAS1 c1_g51_r1 c1_g51_r2 c1_r2_51
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g51_r2 c1_g37 c1_g50 (checkGridWF_sound 19 c1_g51_r2 c1_wf_51_r2) c1_sp_51 c1_neg_37 c1_neg_50))
private theorem c1_neg_52 : GridNeg 19 BIAS1 c1_g52 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g52 c1_g4 c1_g51 (checkGridWF_sound 19 c1_g52 c1_wf_52) c1_sp_52 c1_neg_4 c1_neg_51
private theorem c1_neg_58 : GridNeg 19 BIAS1 c1_g58 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g58 c1_g56 c1_g57 (checkGridWF_sound 19 c1_g58 c1_wf_58) c1_sp_58 c1_neg_56 c1_neg_57
private theorem c1_neg_60 : GridNeg 19 BIAS1 c1_g60 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g60 c1_g58 c1_g59 (checkGridWF_sound 19 c1_g60 c1_wf_60) c1_sp_60 c1_neg_58 c1_neg_59
private theorem c1_neg_62 : GridNeg 19 BIAS1 c1_g62 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g62 c1_g62_r1 c1_r1_62
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g62_r1 c1_g60 c1_g61 (checkGridWF_sound 19 c1_g62_r1 c1_wf_62_r1) c1_sp_62 c1_neg_60 c1_neg_61)
private theorem c1_neg_63 : GridNeg 19 BIAS1 c1_g63 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g63 c1_g55 c1_g62 (checkGridWF_sound 19 c1_g63 c1_wf_63) c1_sp_63 c1_neg_55 c1_neg_62
private theorem c1_neg_64 : GridNeg 19 BIAS1 c1_g64 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g64 c1_g64_r1 c1_r1_64
    (gridNeg_of_rot_eq 19 BIAS1 c1_g64_r1 c1_g64_r2 c1_r2_64
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g64_r2 c1_g54 c1_g63 (checkGridWF_sound 19 c1_g64_r2 c1_wf_64_r2) c1_sp_64 c1_neg_54 c1_neg_63))
private theorem c1_neg_66 : GridNeg 19 BIAS1 c1_g66 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g66 c1_g66_r1 c1_r1_66
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g66_r1 c1_g64 c1_g65 (checkGridWF_sound 19 c1_g66_r1 c1_wf_66_r1) c1_sp_66 c1_neg_64 c1_neg_65)
private theorem c1_neg_67 : GridNeg 19 BIAS1 c1_g67 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g67 c1_g67_r1 c1_r1_67
    (gridNeg_of_rot_eq 19 BIAS1 c1_g67_r1 c1_g67_r2 c1_r2_67
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g67_r2 c1_g53 c1_g66 (checkGridWF_sound 19 c1_g67_r2 c1_wf_67_r2) c1_sp_67 c1_neg_53 c1_neg_66))
private theorem c1_neg_69 : GridNeg 19 BIAS1 c1_g69 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g69 c1_g67 c1_g68 (checkGridWF_sound 19 c1_g69 c1_wf_69) c1_sp_69 c1_neg_67 c1_neg_68
private theorem c1_neg_71 : GridNeg 19 BIAS1 c1_g71 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g71 c1_g71_r1 c1_r1_71
    (gridNeg_of_rot_eq 19 BIAS1 c1_g71_r1 c1_g71_r2 c1_r2_71
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g71_r2 c1_g69 c1_g70 (checkGridWF_sound 19 c1_g71_r2 c1_wf_71_r2) c1_sp_71 c1_neg_69 c1_neg_70))
private theorem c1_neg_76 : GridNeg 19 BIAS1 c1_g76 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g76 c1_g74 c1_g75 (checkGridWF_sound 19 c1_g76 c1_wf_76) c1_sp_76 c1_neg_74 c1_neg_75
private theorem c1_neg_77 : GridNeg 19 BIAS1 c1_g77 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g77 c1_g73 c1_g76 (checkGridWF_sound 19 c1_g77 c1_wf_77) c1_sp_77 c1_neg_73 c1_neg_76
private theorem c1_neg_78 : GridNeg 19 BIAS1 c1_g78 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g78 c1_g72 c1_g77 (checkGridWF_sound 19 c1_g78 c1_wf_78) c1_sp_78 c1_neg_72 c1_neg_77
private theorem c1_neg_79 : GridNeg 19 BIAS1 c1_g79 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g79 c1_g71 c1_g78 (checkGridWF_sound 19 c1_g79 c1_wf_79) c1_sp_79 c1_neg_71 c1_neg_78
private theorem c1_neg_88 : GridNeg 19 BIAS1 c1_g88 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g88 c1_g88_r1 c1_r1_88
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g88_r1 c1_g86 c1_g87 (checkGridWF_sound 19 c1_g88_r1 c1_wf_88_r1) c1_sp_88 c1_neg_86 c1_neg_87)
private theorem c1_neg_89 : GridNeg 19 BIAS1 c1_g89 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g89 c1_g89_r1 c1_r1_89
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g89_r1 c1_g85 c1_g88 (checkGridWF_sound 19 c1_g89_r1 c1_wf_89_r1) c1_sp_89 c1_neg_85 c1_neg_88)
private theorem c1_neg_91 : GridNeg 19 BIAS1 c1_g91 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g91 c1_g89 c1_g90 (checkGridWF_sound 19 c1_g91 c1_wf_91) c1_sp_91 c1_neg_89 c1_neg_90
private theorem c1_neg_93 : GridNeg 19 BIAS1 c1_g93 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g93 c1_g93_r1 c1_r1_93
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g93_r1 c1_g91 c1_g92 (checkGridWF_sound 19 c1_g93_r1 c1_wf_93_r1) c1_sp_93 c1_neg_91 c1_neg_92)
private theorem c1_neg_94 : GridNeg 19 BIAS1 c1_g94 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g94 c1_g94_r1 c1_r1_94
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g94_r1 c1_g84 c1_g93 (checkGridWF_sound 19 c1_g94_r1 c1_wf_94_r1) c1_sp_94 c1_neg_84 c1_neg_93)
private theorem c1_neg_95 : GridNeg 19 BIAS1 c1_g95 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g95 c1_g83 c1_g94 (checkGridWF_sound 19 c1_g95 c1_wf_95) c1_sp_95 c1_neg_83 c1_neg_94
private theorem c1_neg_96 : GridNeg 19 BIAS1 c1_g96 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g96 c1_g82 c1_g95 (checkGridWF_sound 19 c1_g96 c1_wf_96) c1_sp_96 c1_neg_82 c1_neg_95
private theorem c1_neg_97 : GridNeg 19 BIAS1 c1_g97 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g97 c1_g81 c1_g96 (checkGridWF_sound 19 c1_g97 c1_wf_97) c1_sp_97 c1_neg_81 c1_neg_96
private theorem c1_neg_98 : GridNeg 19 BIAS1 c1_g98 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g98 c1_g98_r1 c1_r1_98
    (gridNeg_of_rot_eq 19 BIAS1 c1_g98_r1 c1_g98_r2 c1_r2_98
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g98_r2 c1_g80 c1_g97 (checkGridWF_sound 19 c1_g98_r2 c1_wf_98_r2) c1_sp_98 c1_neg_80 c1_neg_97))
private theorem c1_neg_105 : GridNeg 19 BIAS1 c1_g105 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g105 c1_g103 c1_g104 (checkGridWF_sound 19 c1_g105 c1_wf_105) c1_sp_105 c1_neg_103 c1_neg_104
private theorem c1_neg_106 : GridNeg 19 BIAS1 c1_g106 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g106 c1_g102 c1_g105 (checkGridWF_sound 19 c1_g106 c1_wf_106) c1_sp_106 c1_neg_102 c1_neg_105
private theorem c1_neg_107 : GridNeg 19 BIAS1 c1_g107 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g107 c1_g101 c1_g106 (checkGridWF_sound 19 c1_g107 c1_wf_107) c1_sp_107 c1_neg_101 c1_neg_106
private theorem c1_neg_108 : GridNeg 19 BIAS1 c1_g108 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g108 c1_g100 c1_g107 (checkGridWF_sound 19 c1_g108 c1_wf_108) c1_sp_108 c1_neg_100 c1_neg_107
private theorem c1_neg_109 : GridNeg 19 BIAS1 c1_g109 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g109 c1_g109_r1 c1_r1_109
    (gridNeg_of_rot_eq 19 BIAS1 c1_g109_r1 c1_g109_r2 c1_r2_109
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g109_r2 c1_g99 c1_g108 (checkGridWF_sound 19 c1_g109_r2 c1_wf_109_r2) c1_sp_109 c1_neg_99 c1_neg_108))
private theorem c1_neg_111 : GridNeg 19 BIAS1 c1_g111 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g111 c1_g109 c1_g110 (checkGridWF_sound 19 c1_g111 c1_wf_111) c1_sp_111 c1_neg_109 c1_neg_110
private theorem c1_neg_113 : GridNeg 19 BIAS1 c1_g113 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g113 c1_g113_r1 c1_r1_113
    (gridNeg_of_rot_eq 19 BIAS1 c1_g113_r1 c1_g113_r2 c1_r2_113
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g113_r2 c1_g111 c1_g112 (checkGridWF_sound 19 c1_g113_r2 c1_wf_113_r2) c1_sp_113 c1_neg_111 c1_neg_112))
private theorem c1_neg_115 : GridNeg 19 BIAS1 c1_g115 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g115 c1_g113 c1_g114 (checkGridWF_sound 19 c1_g115 c1_wf_115) c1_sp_115 c1_neg_113 c1_neg_114
private theorem c1_neg_117 : GridNeg 19 BIAS1 c1_g117 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g117 c1_g117_r1 c1_r1_117
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g117_r1 c1_g115 c1_g116 (checkGridWF_sound 19 c1_g117_r1 c1_wf_117_r1) c1_sp_117 c1_neg_115 c1_neg_116)
private theorem c1_neg_118 : GridNeg 19 BIAS1 c1_g118 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g118 c1_g118_r1 c1_r1_118
    (gridNeg_of_rot_eq 19 BIAS1 c1_g118_r1 c1_g118_r2 c1_r2_118
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g118_r2 c1_g98 c1_g117 (checkGridWF_sound 19 c1_g118_r2 c1_wf_118_r2) c1_sp_118 c1_neg_98 c1_neg_117))
private theorem c1_neg_122 : GridNeg 19 BIAS1 c1_g122 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g122 c1_g122_r1 c1_r1_122
    (gridNeg_of_rot_eq 19 BIAS1 c1_g122_r1 c1_g122_r2 c1_r2_122
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g122_r2 c1_g120 c1_g121 (checkGridWF_sound 19 c1_g122_r2 c1_wf_122_r2) c1_sp_122 c1_neg_120 c1_neg_121))
private theorem c1_neg_124 : GridNeg 19 BIAS1 c1_g124 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g124 c1_g124_r1 c1_r1_124
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g124_r1 c1_g122 c1_g123 (checkGridWF_sound 19 c1_g124_r1 c1_wf_124_r1) c1_sp_124 c1_neg_122 c1_neg_123)
private theorem c1_neg_125 : GridNeg 19 BIAS1 c1_g125 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g125 c1_g125_r1 c1_r1_125
    (gridNeg_of_rot_eq 19 BIAS1 c1_g125_r1 c1_g125_r2 c1_r2_125
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g125_r2 c1_g119 c1_g124 (checkGridWF_sound 19 c1_g125_r2 c1_wf_125_r2) c1_sp_125 c1_neg_119 c1_neg_124))
private theorem c1_neg_127 : GridNeg 19 BIAS1 c1_g127 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g127 c1_g127_r1 c1_r1_127
    (gridNeg_of_rot_eq 19 BIAS1 c1_g127_r1 c1_g127_r2 c1_r2_127
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g127_r2 c1_g125 c1_g126 (checkGridWF_sound 19 c1_g127_r2 c1_wf_127_r2) c1_sp_127 c1_neg_125 c1_neg_126))
private theorem c1_neg_128 : GridNeg 19 BIAS1 c1_g128 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g128 c1_g118 c1_g127 (checkGridWF_sound 19 c1_g128 c1_wf_128) c1_sp_128 c1_neg_118 c1_neg_127
private theorem c1_neg_133 : GridNeg 19 BIAS1 c1_g133 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g133 c1_g133_r1 c1_r1_133
    (gridNeg_of_rot_eq 19 BIAS1 c1_g133_r1 c1_g133_r2 c1_r2_133
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g133_r2 c1_g131 c1_g132 (checkGridWF_sound 19 c1_g133_r2 c1_wf_133_r2) c1_sp_133 c1_neg_131 c1_neg_132))
private theorem c1_neg_134 : GridNeg 19 BIAS1 c1_g134 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g134 c1_g130 c1_g133 (checkGridWF_sound 19 c1_g134 c1_wf_134) c1_sp_134 c1_neg_130 c1_neg_133
private theorem c1_neg_136 : GridNeg 19 BIAS1 c1_g136 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g136 c1_g136_r1 c1_r1_136
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g136_r1 c1_g134 c1_g135 (checkGridWF_sound 19 c1_g136_r1 c1_wf_136_r1) c1_sp_136 c1_neg_134 c1_neg_135)
private theorem c1_neg_137 : GridNeg 19 BIAS1 c1_g137 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g137 c1_g137_r1 c1_r1_137
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g137_r1 c1_g129 c1_g136 (checkGridWF_sound 19 c1_g137_r1 c1_wf_137_r1) c1_sp_137 c1_neg_129 c1_neg_136)
private theorem c1_neg_138 : GridNeg 19 BIAS1 c1_g138 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g138 c1_g128 c1_g137 (checkGridWF_sound 19 c1_g138 c1_wf_138) c1_sp_138 c1_neg_128 c1_neg_137
private theorem c1_neg_142 : GridNeg 19 BIAS1 c1_g142 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g142 c1_g140 c1_g141 (checkGridWF_sound 19 c1_g142 c1_wf_142) c1_sp_142 c1_neg_140 c1_neg_141
private theorem c1_neg_143 : GridNeg 19 BIAS1 c1_g143 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g143 c1_g143_r1 c1_r1_143
    (gridNeg_of_rot_eq 19 BIAS1 c1_g143_r1 c1_g143_r2 c1_r2_143
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g143_r2 c1_g139 c1_g142 (checkGridWF_sound 19 c1_g143_r2 c1_wf_143_r2) c1_sp_143 c1_neg_139 c1_neg_142))
private theorem c1_neg_145 : GridNeg 19 BIAS1 c1_g145 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g145 c1_g145_r1 c1_r1_145
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g145_r1 c1_g143 c1_g144 (checkGridWF_sound 19 c1_g145_r1 c1_wf_145_r1) c1_sp_145 c1_neg_143 c1_neg_144)
private theorem c1_neg_147 : GridNeg 19 BIAS1 c1_g147 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g147 c1_g145 c1_g146 (checkGridWF_sound 19 c1_g147 c1_wf_147) c1_sp_147 c1_neg_145 c1_neg_146
private theorem c1_neg_153 : GridNeg 19 BIAS1 c1_g153 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g153 c1_g153_r1 c1_r1_153
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g153_r1 c1_g151 c1_g152 (checkGridWF_sound 19 c1_g153_r1 c1_wf_153_r1) c1_sp_153 c1_neg_151 c1_neg_152)
private theorem c1_neg_155 : GridNeg 19 BIAS1 c1_g155 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g155 c1_g153 c1_g154 (checkGridWF_sound 19 c1_g155 c1_wf_155) c1_sp_155 c1_neg_153 c1_neg_154
private theorem c1_neg_156 : GridNeg 19 BIAS1 c1_g156 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g156 c1_g150 c1_g155 (checkGridWF_sound 19 c1_g156 c1_wf_156) c1_sp_156 c1_neg_150 c1_neg_155
private theorem c1_neg_160 : GridNeg 19 BIAS1 c1_g160 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g160 c1_g158 c1_g159 (checkGridWF_sound 19 c1_g160 c1_wf_160) c1_sp_160 c1_neg_158 c1_neg_159
private theorem c1_neg_161 : GridNeg 19 BIAS1 c1_g161 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g161 c1_g157 c1_g160 (checkGridWF_sound 19 c1_g161 c1_wf_161) c1_sp_161 c1_neg_157 c1_neg_160
private theorem c1_neg_162 : GridNeg 19 BIAS1 c1_g162 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g162 c1_g162_r1 c1_r1_162
    (gridNeg_of_rot_eq 19 BIAS1 c1_g162_r1 c1_g162_r2 c1_r2_162
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g162_r2 c1_g156 c1_g161 (checkGridWF_sound 19 c1_g162_r2 c1_wf_162_r2) c1_sp_162 c1_neg_156 c1_neg_161))
private theorem c1_neg_164 : GridNeg 19 BIAS1 c1_g164 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g164 c1_g164_r1 c1_r1_164
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g164_r1 c1_g162 c1_g163 (checkGridWF_sound 19 c1_g164_r1 c1_wf_164_r1) c1_sp_164 c1_neg_162 c1_neg_163)
private theorem c1_neg_165 : GridNeg 19 BIAS1 c1_g165 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g165 c1_g165_r1 c1_r1_165
    (gridNeg_of_rot_eq 19 BIAS1 c1_g165_r1 c1_g165_r2 c1_r2_165
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g165_r2 c1_g149 c1_g164 (checkGridWF_sound 19 c1_g165_r2 c1_wf_165_r2) c1_sp_165 c1_neg_149 c1_neg_164))
private theorem c1_neg_166 : GridNeg 19 BIAS1 c1_g166 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g166 c1_g148 c1_g165 (checkGridWF_sound 19 c1_g166 c1_wf_166) c1_sp_166 c1_neg_148 c1_neg_165
private theorem c1_neg_168 : GridNeg 19 BIAS1 c1_g168 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g168 c1_g168_r1 c1_r1_168
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g168_r1 c1_g166 c1_g167 (checkGridWF_sound 19 c1_g168_r1 c1_wf_168_r1) c1_sp_168 c1_neg_166 c1_neg_167)
private theorem c1_neg_169 : GridNeg 19 BIAS1 c1_g169 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g169 c1_g169_r1 c1_r1_169
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g169_r1 c1_g147 c1_g168 (checkGridWF_sound 19 c1_g169_r1 c1_wf_169_r1) c1_sp_169 c1_neg_147 c1_neg_168)
private theorem c1_neg_170 : GridNeg 19 BIAS1 c1_g170 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g170 c1_g170_r1 c1_r1_170
    (gridNeg_of_rot_eq 19 BIAS1 c1_g170_r1 c1_g170_r2 c1_r2_170
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g170_r2 c1_g138 c1_g169 (checkGridWF_sound 19 c1_g170_r2 c1_wf_170_r2) c1_sp_170 c1_neg_138 c1_neg_169))
private theorem c1_neg_171 : GridNeg 19 BIAS1 c1_g171 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g171 c1_g171_r1 c1_r1_171
    (gridNeg_of_rot_eq 19 BIAS1 c1_g171_r1 c1_g171_r2 c1_r2_171
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g171_r2 c1_g79 c1_g170 (checkGridWF_sound 19 c1_g171_r2 c1_wf_171_r2) c1_sp_171 c1_neg_79 c1_neg_170))
private theorem c1_neg_174 : GridNeg 19 BIAS1 c1_g174 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g174 c1_g172 c1_g173 (checkGridWF_sound 19 c1_g174 c1_wf_174) c1_sp_174 c1_neg_172 c1_neg_173
private theorem c1_neg_176 : GridNeg 19 BIAS1 c1_g176 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g176 c1_g176_r1 c1_r1_176
    (gridNeg_of_rot_eq 19 BIAS1 c1_g176_r1 c1_g176_r2 c1_r2_176
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g176_r2 c1_g174 c1_g175 (checkGridWF_sound 19 c1_g176_r2 c1_wf_176_r2) c1_sp_176 c1_neg_174 c1_neg_175))
private theorem c1_neg_179 : GridNeg 19 BIAS1 c1_g179 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g179 c1_g179_r1 c1_r1_179
    (gridNeg_of_rot_eq 19 BIAS1 c1_g179_r1 c1_g179_r2 c1_r2_179
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g179_r2 c1_g177 c1_g178 (checkGridWF_sound 19 c1_g179_r2 c1_wf_179_r2) c1_sp_179 c1_neg_177 c1_neg_178))
private theorem c1_neg_183 : GridNeg 19 BIAS1 c1_g183 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g183 c1_g181 c1_g182 (checkGridWF_sound 19 c1_g183 c1_wf_183) c1_sp_183 c1_neg_181 c1_neg_182
private theorem c1_neg_184 : GridNeg 19 BIAS1 c1_g184 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g184 c1_g184_r1 c1_r1_184
    (gridNeg_of_rot_eq 19 BIAS1 c1_g184_r1 c1_g184_r2 c1_r2_184
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g184_r2 c1_g180 c1_g183 (checkGridWF_sound 19 c1_g184_r2 c1_wf_184_r2) c1_sp_184 c1_neg_180 c1_neg_183))
private theorem c1_neg_192 : GridNeg 19 BIAS1 c1_g192 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g192 c1_g192_r1 c1_r1_192
    (gridNeg_of_rot_eq 19 BIAS1 c1_g192_r1 c1_g192_r2 c1_r2_192
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g192_r2 c1_g190 c1_g191 (checkGridWF_sound 19 c1_g192_r2 c1_wf_192_r2) c1_sp_192 c1_neg_190 c1_neg_191))
private theorem c1_neg_193 : GridNeg 19 BIAS1 c1_g193 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g193 c1_g193_r1 c1_r1_193
    (gridNeg_of_rot_eq 19 BIAS1 c1_g193_r1 c1_g193_r2 c1_r2_193
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g193_r2 c1_g189 c1_g192 (checkGridWF_sound 19 c1_g193_r2 c1_wf_193_r2) c1_sp_193 c1_neg_189 c1_neg_192))
private theorem c1_neg_194 : GridNeg 19 BIAS1 c1_g194 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g194 c1_g188 c1_g193 (checkGridWF_sound 19 c1_g194 c1_wf_194) c1_sp_194 c1_neg_188 c1_neg_193
private theorem c1_neg_195 : GridNeg 19 BIAS1 c1_g195 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g195 c1_g187 c1_g194 (checkGridWF_sound 19 c1_g195 c1_wf_195) c1_sp_195 c1_neg_187 c1_neg_194
private theorem c1_neg_197 : GridNeg 19 BIAS1 c1_g197 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g197 c1_g195 c1_g196 (checkGridWF_sound 19 c1_g197 c1_wf_197) c1_sp_197 c1_neg_195 c1_neg_196
private theorem c1_neg_199 : GridNeg 19 BIAS1 c1_g199 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g199 c1_g197 c1_g198 (checkGridWF_sound 19 c1_g199 c1_wf_199) c1_sp_199 c1_neg_197 c1_neg_198
private theorem c1_neg_201 : GridNeg 19 BIAS1 c1_g201 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g201 c1_g201_r1 c1_r1_201
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g201_r1 c1_g199 c1_g200 (checkGridWF_sound 19 c1_g201_r1 c1_wf_201_r1) c1_sp_201 c1_neg_199 c1_neg_200)
private theorem c1_neg_202 : GridNeg 19 BIAS1 c1_g202 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g202 c1_g202_r1 c1_r1_202
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g202_r1 c1_g186 c1_g201 (checkGridWF_sound 19 c1_g202_r1 c1_wf_202_r1) c1_sp_202 c1_neg_186 c1_neg_201)
private theorem c1_neg_203 : GridNeg 19 BIAS1 c1_g203 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g203 c1_g185 c1_g202 (checkGridWF_sound 19 c1_g203 c1_wf_203) c1_sp_203 c1_neg_185 c1_neg_202
private theorem c1_neg_205 : GridNeg 19 BIAS1 c1_g205 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g205 c1_g205_r1 c1_r1_205
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g205_r1 c1_g203 c1_g204 (checkGridWF_sound 19 c1_g205_r1 c1_wf_205_r1) c1_sp_205 c1_neg_203 c1_neg_204)
private theorem c1_neg_209 : GridNeg 19 BIAS1 c1_g209 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g209 c1_g207 c1_g208 (checkGridWF_sound 19 c1_g209 c1_wf_209) c1_sp_209 c1_neg_207 c1_neg_208
private theorem c1_neg_210 : GridNeg 19 BIAS1 c1_g210 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g210 c1_g210_r1 c1_r1_210
    (gridNeg_of_rot_eq 19 BIAS1 c1_g210_r1 c1_g210_r2 c1_r2_210
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g210_r2 c1_g206 c1_g209 (checkGridWF_sound 19 c1_g210_r2 c1_wf_210_r2) c1_sp_210 c1_neg_206 c1_neg_209))
private theorem c1_neg_211 : GridNeg 19 BIAS1 c1_g211 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g211 c1_g205 c1_g210 (checkGridWF_sound 19 c1_g211 c1_wf_211) c1_sp_211 c1_neg_205 c1_neg_210
private theorem c1_neg_212 : GridNeg 19 BIAS1 c1_g212 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g212 c1_g212_r1 c1_r1_212
    (gridNeg_of_rot_eq 19 BIAS1 c1_g212_r1 c1_g212_r2 c1_r2_212
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g212_r2 c1_g184 c1_g211 (checkGridWF_sound 19 c1_g212_r2 c1_wf_212_r2) c1_sp_212 c1_neg_184 c1_neg_211))
private theorem c1_neg_216 : GridNeg 19 BIAS1 c1_g216 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g216 c1_g214 c1_g215 (checkGridWF_sound 19 c1_g216 c1_wf_216) c1_sp_216 c1_neg_214 c1_neg_215
private theorem c1_neg_218 : GridNeg 19 BIAS1 c1_g218 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g218 c1_g218_r1 c1_r1_218
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g218_r1 c1_g216 c1_g217 (checkGridWF_sound 19 c1_g218_r1 c1_wf_218_r1) c1_sp_218 c1_neg_216 c1_neg_217)
private theorem c1_neg_219 : GridNeg 19 BIAS1 c1_g219 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g219 c1_g219_r1 c1_r1_219
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g219_r1 c1_g213 c1_g218 (checkGridWF_sound 19 c1_g219_r1 c1_wf_219_r1) c1_sp_219 c1_neg_213 c1_neg_218)
private theorem c1_neg_220 : GridNeg 19 BIAS1 c1_g220 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g220 c1_g220_r1 c1_r1_220
    (gridNeg_of_rot_eq 19 BIAS1 c1_g220_r1 c1_g220_r2 c1_r2_220
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g220_r2 c1_g212 c1_g219 (checkGridWF_sound 19 c1_g220_r2 c1_wf_220_r2) c1_sp_220 c1_neg_212 c1_neg_219))
private theorem c1_neg_221 : GridNeg 19 BIAS1 c1_g221 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g221 c1_g221_r1 c1_r1_221
    (gridNeg_of_rot_eq 19 BIAS1 c1_g221_r1 c1_g221_r2 c1_r2_221
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g221_r2 c1_g179 c1_g220 (checkGridWF_sound 19 c1_g221_r2 c1_wf_221_r2) c1_sp_221 c1_neg_179 c1_neg_220))
private theorem c1_neg_224 : GridNeg 19 BIAS1 c1_g224 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g224 c1_g224_r1 c1_r1_224
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g224_r1 c1_g222 c1_g223 (checkGridWF_sound 19 c1_g224_r1 c1_wf_224_r1) c1_sp_224 c1_neg_222 c1_neg_223)
private theorem c1_neg_226 : GridNeg 19 BIAS1 c1_g226 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g226 c1_g224 c1_g225 (checkGridWF_sound 19 c1_g226 c1_wf_226) c1_sp_226 c1_neg_224 c1_neg_225
private theorem c1_neg_227 : GridNeg 19 BIAS1 c1_g227 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g227 c1_g227_r1 c1_r1_227
    (gridNeg_of_rot_eq 19 BIAS1 c1_g227_r1 c1_g227_r2 c1_r2_227
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g227_r2 c1_g221 c1_g226 (checkGridWF_sound 19 c1_g227_r2 c1_wf_227_r2) c1_sp_227 c1_neg_221 c1_neg_226))
private theorem c1_neg_232 : GridNeg 19 BIAS1 c1_g232 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g232 c1_g232_r1 c1_r1_232
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g232_r1 c1_g230 c1_g231 (checkGridWF_sound 19 c1_g232_r1 c1_wf_232_r1) c1_sp_232 c1_neg_230 c1_neg_231)
private theorem c1_neg_234 : GridNeg 19 BIAS1 c1_g234 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g234 c1_g232 c1_g233 (checkGridWF_sound 19 c1_g234 c1_wf_234) c1_sp_234 c1_neg_232 c1_neg_233
private theorem c1_neg_235 : GridNeg 19 BIAS1 c1_g235 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g235 c1_g235_r1 c1_r1_235
    (gridNeg_of_rot_eq 19 BIAS1 c1_g235_r1 c1_g235_r2 c1_r2_235
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g235_r2 c1_g229 c1_g234 (checkGridWF_sound 19 c1_g235_r2 c1_wf_235_r2) c1_sp_235 c1_neg_229 c1_neg_234))
private theorem c1_neg_237 : GridNeg 19 BIAS1 c1_g237 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g237 c1_g235 c1_g236 (checkGridWF_sound 19 c1_g237 c1_wf_237) c1_sp_237 c1_neg_235 c1_neg_236
private theorem c1_neg_239 : GridNeg 19 BIAS1 c1_g239 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g239 c1_g237 c1_g238 (checkGridWF_sound 19 c1_g239 c1_wf_239) c1_sp_239 c1_neg_237 c1_neg_238
private theorem c1_neg_241 : GridNeg 19 BIAS1 c1_g241 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g241 c1_g241_r1 c1_r1_241
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g241_r1 c1_g239 c1_g240 (checkGridWF_sound 19 c1_g241_r1 c1_wf_241_r1) c1_sp_241 c1_neg_239 c1_neg_240)
private theorem c1_neg_242 : GridNeg 19 BIAS1 c1_g242 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g242 c1_g242_r1 c1_r1_242
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g242_r1 c1_g228 c1_g241 (checkGridWF_sound 19 c1_g242_r1 c1_wf_242_r1) c1_sp_242 c1_neg_228 c1_neg_241)
private theorem c1_neg_243 : GridNeg 19 BIAS1 c1_g243 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g243 c1_g227 c1_g242 (checkGridWF_sound 19 c1_g243 c1_wf_243) c1_sp_243 c1_neg_227 c1_neg_242
private theorem c1_neg_247 : GridNeg 19 BIAS1 c1_g247 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g247 c1_g245 c1_g246 (checkGridWF_sound 19 c1_g247 c1_wf_247) c1_sp_247 c1_neg_245 c1_neg_246
private theorem c1_neg_254 : GridNeg 19 BIAS1 c1_g254 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g254 c1_g252 c1_g253 (checkGridWF_sound 19 c1_g254 c1_wf_254) c1_sp_254 c1_neg_252 c1_neg_253
private theorem c1_neg_255 : GridNeg 19 BIAS1 c1_g255 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g255 c1_g251 c1_g254 (checkGridWF_sound 19 c1_g255 c1_wf_255) c1_sp_255 c1_neg_251 c1_neg_254
private theorem c1_neg_256 : GridNeg 19 BIAS1 c1_g256 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g256 c1_g256_r1 c1_r1_256
    (gridNeg_of_rot_eq 19 BIAS1 c1_g256_r1 c1_g256_r2 c1_r2_256
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g256_r2 c1_g250 c1_g255 (checkGridWF_sound 19 c1_g256_r2 c1_wf_256_r2) c1_sp_256 c1_neg_250 c1_neg_255))
private theorem c1_neg_258 : GridNeg 19 BIAS1 c1_g258 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g258 c1_g258_r1 c1_r1_258
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g258_r1 c1_g256 c1_g257 (checkGridWF_sound 19 c1_g258_r1 c1_wf_258_r1) c1_sp_258 c1_neg_256 c1_neg_257)
private theorem c1_neg_259 : GridNeg 19 BIAS1 c1_g259 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g259 c1_g259_r1 c1_r1_259
    (gridNeg_of_rot_eq 19 BIAS1 c1_g259_r1 c1_g259_r2 c1_r2_259
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g259_r2 c1_g249 c1_g258 (checkGridWF_sound 19 c1_g259_r2 c1_wf_259_r2) c1_sp_259 c1_neg_249 c1_neg_258))
private theorem c1_neg_260 : GridNeg 19 BIAS1 c1_g260 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g260 c1_g248 c1_g259 (checkGridWF_sound 19 c1_g260 c1_wf_260) c1_sp_260 c1_neg_248 c1_neg_259
private theorem c1_neg_262 : GridNeg 19 BIAS1 c1_g262 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g262 c1_g262_r1 c1_r1_262
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g262_r1 c1_g260 c1_g261 (checkGridWF_sound 19 c1_g262_r1 c1_wf_262_r1) c1_sp_262 c1_neg_260 c1_neg_261)
private theorem c1_neg_263 : GridNeg 19 BIAS1 c1_g263 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g263 c1_g247 c1_g262 (checkGridWF_sound 19 c1_g263 c1_wf_263) c1_sp_263 c1_neg_247 c1_neg_262
private theorem c1_neg_264 : GridNeg 19 BIAS1 c1_g264 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g264 c1_g264_r1 c1_r1_264
    (gridNeg_of_rot_eq 19 BIAS1 c1_g264_r1 c1_g264_r2 c1_r2_264
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g264_r2 c1_g244 c1_g263 (checkGridWF_sound 19 c1_g264_r2 c1_wf_264_r2) c1_sp_264 c1_neg_244 c1_neg_263))
private theorem c1_neg_266 : GridNeg 19 BIAS1 c1_g266 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g266 c1_g266_r1 c1_r1_266
    (gridNeg_of_rot_eq 19 BIAS1 c1_g266_r1 c1_g266_r2 c1_r2_266
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g266_r2 c1_g264 c1_g265 (checkGridWF_sound 19 c1_g266_r2 c1_wf_266_r2) c1_sp_266 c1_neg_264 c1_neg_265))
private theorem c1_neg_274 : GridNeg 19 BIAS1 c1_g274 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g274 c1_g274_r1 c1_r1_274
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g274_r1 c1_g272 c1_g273 (checkGridWF_sound 19 c1_g274_r1 c1_wf_274_r1) c1_sp_274 c1_neg_272 c1_neg_273)
private theorem c1_neg_275 : GridNeg 19 BIAS1 c1_g275 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g275 c1_g271 c1_g274 (checkGridWF_sound 19 c1_g275 c1_wf_275) c1_sp_275 c1_neg_271 c1_neg_274
private theorem c1_neg_276 : GridNeg 19 BIAS1 c1_g276 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g276 c1_g276_r1 c1_r1_276
    (gridNeg_of_rot_eq 19 BIAS1 c1_g276_r1 c1_g276_r2 c1_r2_276
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g276_r2 c1_g270 c1_g275 (checkGridWF_sound 19 c1_g276_r2 c1_wf_276_r2) c1_sp_276 c1_neg_270 c1_neg_275))
private theorem c1_neg_278 : GridNeg 19 BIAS1 c1_g278 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g278 c1_g276 c1_g277 (checkGridWF_sound 19 c1_g278 c1_wf_278) c1_sp_278 c1_neg_276 c1_neg_277
private theorem c1_neg_280 : GridNeg 19 BIAS1 c1_g280 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g280 c1_g280_r1 c1_r1_280
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g280_r1 c1_g278 c1_g279 (checkGridWF_sound 19 c1_g280_r1 c1_wf_280_r1) c1_sp_280 c1_neg_278 c1_neg_279)
private theorem c1_neg_281 : GridNeg 19 BIAS1 c1_g281 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g281 c1_g269 c1_g280 (checkGridWF_sound 19 c1_g281 c1_wf_281) c1_sp_281 c1_neg_269 c1_neg_280
private theorem c1_neg_283 : GridNeg 19 BIAS1 c1_g283 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g283 c1_g281 c1_g282 (checkGridWF_sound 19 c1_g283 c1_wf_283) c1_sp_283 c1_neg_281 c1_neg_282
private theorem c1_neg_284 : GridNeg 19 BIAS1 c1_g284 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g284 c1_g284_r1 c1_r1_284
    (gridNeg_of_rot_eq 19 BIAS1 c1_g284_r1 c1_g284_r2 c1_r2_284
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g284_r2 c1_g268 c1_g283 (checkGridWF_sound 19 c1_g284_r2 c1_wf_284_r2) c1_sp_284 c1_neg_268 c1_neg_283))
private theorem c1_neg_286 : GridNeg 19 BIAS1 c1_g286 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g286 c1_g284 c1_g285 (checkGridWF_sound 19 c1_g286 c1_wf_286) c1_sp_286 c1_neg_284 c1_neg_285
private theorem c1_neg_288 : GridNeg 19 BIAS1 c1_g288 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g288 c1_g288_r1 c1_r1_288
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g288_r1 c1_g286 c1_g287 (checkGridWF_sound 19 c1_g288_r1 c1_wf_288_r1) c1_sp_288 c1_neg_286 c1_neg_287)
private theorem c1_neg_289 : GridNeg 19 BIAS1 c1_g289 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g289 c1_g289_r1 c1_r1_289
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g289_r1 c1_g267 c1_g288 (checkGridWF_sound 19 c1_g289_r1 c1_wf_289_r1) c1_sp_289 c1_neg_267 c1_neg_288)
private theorem c1_neg_290 : GridNeg 19 BIAS1 c1_g290 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g290 c1_g266 c1_g289 (checkGridWF_sound 19 c1_g290 c1_wf_290) c1_sp_290 c1_neg_266 c1_neg_289
private theorem c1_neg_291 : GridNeg 19 BIAS1 c1_g291 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g291 c1_g291_r1 c1_r1_291
    (gridNeg_of_rot_eq 19 BIAS1 c1_g291_r1 c1_g291_r2 c1_r2_291
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g291_r2 c1_g243 c1_g290 (checkGridWF_sound 19 c1_g291_r2 c1_wf_291_r2) c1_sp_291 c1_neg_243 c1_neg_290))
private theorem c1_neg_292 : GridNeg 19 BIAS1 c1_g292 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g292 c1_g292_r1 c1_r1_292
    (gridNeg_of_rot_eq 19 BIAS1 c1_g292_r1 c1_g292_r2 c1_r2_292
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g292_r2 c1_g176 c1_g291 (checkGridWF_sound 19 c1_g292_r2 c1_wf_292_r2) c1_sp_292 c1_neg_176 c1_neg_291))
private theorem c1_neg_293 : GridNeg 19 BIAS1 c1_g293 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g293 c1_g171 c1_g292 (checkGridWF_sound 19 c1_g293 c1_wf_293) c1_sp_293 c1_neg_171 c1_neg_292
private theorem c1_neg_294 : GridNeg 19 BIAS1 c1_g294 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g294 c1_g52 c1_g293 (checkGridWF_sound 19 c1_g294 c1_wf_294) c1_sp_294 c1_neg_52 c1_neg_293

/-- Chart 1 exact negativity theorem: `y0 ≥ y1 ≥ y2 ≥ 0` and `16/9 ≤ y0` implies `P_monom_scaled y0 y1 y2 < 0`. -/
theorem chart1_neg {y0 y1 y2 : ℝ} (hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hcut : (16 : ℝ) / 9 ≤ y0) :
    P_monom_scaled y0 y1 y2 < 0 := by
  have hy0_pos : (0 : ℝ) < y0 := by linarith
  have ht0_pos : (0 : ℝ) < y0 ^ 2 := sq_pos_of_pos hy0_pos
  have ht0_ne : y0 ^ 2 ≠ 0 := ht0_pos.ne'
  have ht0_ge : (256 : ℝ) / 81 ≤ y0 ^ 2 := by nlinarith
  have ht1_le : y1 ^ 2 ≤ y0 ^ 2 := by nlinarith
  have ht2_le : y2 ^ 2 ≤ y1 ^ 2 := by nlinarith
  have ht2_nn : 0 ≤ y2 ^ 2 := sq_nonneg y2
  set v : ℝ := ((256 : ℝ) / 81) / (y0 ^ 2)
  set u : ℝ := 1 - v
  set p0 : ℝ := 1 - y1 ^ 2 / y0 ^ 2
  set p1 : ℝ := (y1 ^ 2 - y2 ^ 2) / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hv_pos : 0 < v := div_pos (by norm_num) ht0_pos
  have hv_le : v ≤ 1 := (div_le_one ht0_pos).mpr ht0_ge
  have hu_nn : 0 ≤ u := by linarith
  have huv : u + v = 1 := by ring
  have hp0 : 0 ≤ p0 := sub_nonneg.mpr ((div_le_one ht0_pos).mpr ht1_le)
  have hp1 : 0 ≤ p1 := div_nonneg (by linarith) (le_of_lt ht0_pos)
  have hp2 : 0 ≤ p2 := div_nonneg ht2_nn (le_of_lt ht0_pos)
  have hp : p0 + p1 + p2 = 1 := by
    simp only [p0, p1, p2]; field_simp [ht0_ne]; ring
  have hneg_bern : evalB21 19 BIAS1 c1_g294 p0 p1 p2 u v < 0 :=
    c1_neg_294 p0 p1 p2 u v hp0 hp1 hp2 hp hu_nn (le_of_lt hv_pos) huv
  have hlevels_len : levelsChart1Lit.length = 20 := rfl
  have hlevels_get : ∀ d ∈ Finset.range 20, levelsChart1Lit.getD d [] =
      buildChartLevel 19 1 (1, 1, 1) (0, 1, 1) (0, 0, 1) flatMonoms d (wtChart1 d) := by
    intro d hd
    have hd20 : d < 20 := Finset.mem_range.mp hd
    match d with
    | 0 => simpa [levelsChart1Lit] using c1_lvl_eq_0.symm
    | 1 => simpa [levelsChart1Lit] using c1_lvl_eq_1.symm
    | 2 => simpa [levelsChart1Lit] using c1_lvl_eq_2.symm
    | 3 => simpa [levelsChart1Lit] using c1_lvl_eq_3.symm
    | 4 => simpa [levelsChart1Lit] using c1_lvl_eq_4.symm
    | 5 => simpa [levelsChart1Lit] using c1_lvl_eq_5.symm
    | 6 => simpa [levelsChart1Lit] using c1_lvl_eq_6.symm
    | 7 => simpa [levelsChart1Lit] using c1_lvl_eq_7.symm
    | 8 => simpa [levelsChart1Lit] using c1_lvl_eq_8.symm
    | 9 => simpa [levelsChart1Lit] using c1_lvl_eq_9.symm
    | 10 => simpa [levelsChart1Lit] using c1_lvl_eq_10.symm
    | 11 => simpa [levelsChart1Lit] using c1_lvl_eq_11.symm
    | 12 => simpa [levelsChart1Lit] using c1_lvl_eq_12.symm
    | 13 => simpa [levelsChart1Lit] using c1_lvl_eq_13.symm
    | 14 => simpa [levelsChart1Lit] using c1_lvl_eq_14.symm
    | 15 => simpa [levelsChart1Lit] using c1_lvl_eq_15.symm
    | 16 => simpa [levelsChart1Lit] using c1_lvl_eq_16.symm
    | 17 => simpa [levelsChart1Lit] using c1_lvl_eq_17.symm
    | 18 => simpa [levelsChart1Lit] using c1_lvl_eq_18.symm
    | 19 => simpa [levelsChart1Lit] using c1_lvl_eq_19.symm
    | d + 20 => omega
  have hupper : ((S1_NUM : ℝ) / (S1_DEN : ℝ)) *
      (∑ d ∈ Finset.range 20, evalHom2D 19 (levelsChart1Lit.getD d []) p0 p1 p2 * v ^ (19 - 1 * d)) ≤
      evalB21 19 BIAS1 c1_g294 p0 p1 p2 u v := by
    refine evalB21_ge_of_levels 19 1 BIAS1 S1_NUM S1_DEN (by omega) (by omega) (by unfold S1_DEN; omega)
      levelsChart1Lit hlevels_len c1_g294 (checkGridWF_sound 19 c1_g294 c1_wf_294) ?_
      hp0 hp1 hp2 hu_nn (le_of_lt hv_pos) huv
    intro c t j
    if hc0 : c.val < 5 then
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 0 5 levelsChart1Lit c1_g294
        upper_chart1_0 c.val t.val j.val (Nat.zero_le _) hc0 (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    else if hc1 : c.val < 10 then
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 5 10 levelsChart1Lit c1_g294
        upper_chart1_1 c.val t.val j.val (by omega) hc1 (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    else if hc2 : c.val < 15 then
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 10 15 levelsChart1Lit c1_g294
        upper_chart1_2 c.val t.val j.val (by omega) hc2 (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    else
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 15 20 levelsChart1Lit c1_g294
        upper_chart1_3 c.val t.val j.val (by omega) c.isLt (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
  have hsum_eq :
      (∑ d ∈ Finset.range 20, evalHom2D 19 (levelsChart1Lit.getD d []) p0 p1 p2 * v ^ (19 - 1 * d)) =
      (81 * v) ^ 19 * P_monom_scaled y0 y1 y2 := by
    rw [Finset.sum_congr rfl fun d hd => by rw [hlevels_get d hd]]
    rw [sum_buildChartLevel_eq 19 1 (by omega) (1, 1, 1) (0, 1, 1) (0, 0, 1) wtChart1 hp]
    rw [← flatMonoms_eval_eq y0 y1 y2]
    have hmul_sum : ∀ (l : List (SNat × Nat × Nat × Nat)),
        (∀ t ∈ l, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 19) →
        (l.map fun (c, a, b, k) =>
          c.toReal * ((wtChart1 (a + b + k) : ℝ) * v ^ (19 - 1 * (a + b + k)) *
            (((1 : Nat) : ℝ) * p0 + ((1 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2) ^ (1 * a) *
            (((0 : Nat) : ℝ) * p0 + ((1 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2) ^ (1 * b) *
            (((0 : Nat) : ℝ) * p0 + ((0 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2) ^ (1 * k))).sum =
        (81 * v) ^ 19 * (l.map fun (c, a, b, k) => c.toReal * (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons t rest ih =>
        rcases t with ⟨c, a, b, k⟩
        have habk := hl (c, a, b, k) List.mem_cons_self; dsimp only at habk
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add]
        rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
        congr 1
        dsimp only
        have hL1 : ((1 : Nat) : ℝ) * p0 + ((1 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2 = 1 := by
          simp only [Nat.cast_one, one_mul]; exact hp
        have hL2 : ((0 : Nat) : ℝ) * p0 + ((1 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2 = y1 ^ 2 / y0 ^ 2 := by
          simp only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul, p1, p2]
          field_simp [ht0_ne]; ring
        have hL3 : ((0 : Nat) : ℝ) * p0 + ((0 : Nat) : ℝ) * p1 + ((1 : Nat) : ℝ) * p2 = y2 ^ 2 / y0 ^ 2 := by
          simp only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul, p2]
        have hy0_eq : y0 ^ 2 = 256 / (81 * v) := by
          simp only [v]; field_simp [ht0_ne]
        have hy1_eq : y1 ^ 2 = 256 * (y1 ^ 2 / y0 ^ 2) / (81 * v) := by
          simp only [v]; field_simp [ht0_ne]
        have hy2_eq : y2 ^ 2 = 256 * (y2 ^ 2 / y0 ^ 2) / (81 * v) := by
          simp only [v]; field_simp [ht0_ne]
        have hwt : (wtChart1 (a + b + k) : ℝ) = (256 : ℝ) ^ (a + b + k) * (81 : ℝ) ^ (19 - (a + b + k)) := by
          simp only [wtChart1, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h81v : (81 * v) ^ 19 = (81 * v) ^ (19 - (a + b + k)) * (81 * v) ^ (a + b + k) := by
          rw [← pow_add, Nat.sub_add_cancel habk]
        have hne : (81 * v) ≠ 0 := by positivity
        rw [hL1, hL2, hL3, hwt, h81v]
        simp only [one_mul, one_pow, mul_one]
        have h_rhs : (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k =
            (256 : ℝ) ^ (a + b + k) * (y1 ^ 2 / y0 ^ 2) ^ b * (y2 ^ 2 / y0 ^ 2) ^ k / (81 * v) ^ (a + b + k) := by
          rw [hy0_eq, hy1_eq, hy2_eq, div_pow, div_pow, div_pow, mul_pow, mul_pow]
          have hp_sum : (81 * v) ^ (a + b + k) = (81 * v) ^ a * (81 * v) ^ b * (81 * v) ^ k := by
            rw [pow_add, pow_add]
          have hp256 : (256 : ℝ) ^ (a + b + k) = (256 : ℝ) ^ a * (256 : ℝ) ^ b * (256 : ℝ) ^ k := by
            rw [pow_add, pow_add]
          rw [hp_sum, hp256]
          have ha_ne : (81 * v) ^ a ≠ 0 := pow_ne_zero a hne
          have hb_ne : (81 * v) ^ b ≠ 0 := pow_ne_zero b hne
          have hk_ne : (81 * v) ^ k ≠ 0 := pow_ne_zero k hne
          field_simp [ha_ne, hb_ne, hk_ne]; rw [mul_pow, mul_div_assoc, mul_pow]; ring
        have h_rhs_assoc : c.toReal * (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k =
            c.toReal * ((y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k) := by ring
        rw [h_rhs_assoc, h_rhs, mul_pow]
        have habk_ne : (81 * v) ^ (a + b + k) ≠ 0 := pow_ne_zero (a + b + k) hne
        field_simp [habk_ne]
    exact hmul_sum flatMonoms flatMonoms_deg19
  rw [hsum_eq] at hupper
  have hscale_pos : (0 : ℝ) < ((S1_NUM : ℝ) / (S1_DEN : ℝ)) * (81 * v) ^ 19 := by
    unfold S1_NUM S1_DEN; positivity
  have hprod_neg : ((S1_NUM : ℝ) / (S1_DEN : ℝ)) * (81 * v) ^ 19 * P_monom_scaled y0 y1 y2 < 0 := by
    linarith [mul_assoc ((S1_NUM : ℝ) / (S1_DEN : ℝ)) ((81 * v) ^ 19) (P_monom_scaled y0 y1 y2)]
  nlinarith

end Tet
