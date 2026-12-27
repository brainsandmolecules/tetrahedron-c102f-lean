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
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36
public import Tet.CertExt1Grids37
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

Chart 1 exact exterior negativity certificate (`y0 ≥ y1 ≥ y2 ≥ 0`, `y0 ≥ 21/10`, degree 19):
- Degree-19 homogeneous Bernstein grid with 441 checkpointed exact biased-`Nat` nodes
- Proves **`chart1_neg`**: `0 ≤ y2 → y2 ≤ y1 → y1 ≤ y0 → 21/10 ≤ y0 → P_monom_scaled y0 y1 y2 < 0`.

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

def S1_NUM : Nat := 128
def S1_DEN : Nat := 5767511795841746325610829330525676181515398848328659834465634051988080640

noncomputable def levelsChart1Lit : List (List (List SNat)) := [c1_lvl_0, c1_lvl_1, c1_lvl_2, c1_lvl_3, c1_lvl_4, c1_lvl_5, c1_lvl_6, c1_lvl_7, c1_lvl_8, c1_lvl_9, c1_lvl_10, c1_lvl_11, c1_lvl_12, c1_lvl_13, c1_lvl_14, c1_lvl_15, c1_lvl_16, c1_lvl_17, c1_lvl_18, c1_lvl_19]

set_option maxHeartbeats 2000000 in
private theorem upper_chart1_0 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 0 5 levelsChart1Lit c1_g440 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem upper_chart1_1 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 5 10 levelsChart1Lit c1_g440 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem upper_chart1_2 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 10 15 levelsChart1Lit c1_g440 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem upper_chart1_3 : checkRootUpperRange 19 1 BIAS1 S1_NUM S1_DEN 15 20 levelsChart1Lit c1_g440 = true := rfl

private theorem c1_neg_2 : GridNeg 19 BIAS1 c1_g2 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g2 c1_g0 c1_g1 (checkGridWF_sound 19 c1_g2 c1_wf_2) c1_sp_2 c1_neg_0 c1_neg_1
private theorem c1_neg_4 : GridNeg 19 BIAS1 c1_g4 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g4 c1_g4_r1 c1_r1_4
    (gridNeg_of_rot_eq 19 BIAS1 c1_g4_r1 c1_g4_r2 c1_r2_4
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g4_r2 c1_g2 c1_g3 (checkGridWF_sound 19 c1_g4_r2 c1_wf_4_r2) c1_sp_4 c1_neg_2 c1_neg_3))
private theorem c1_neg_10 : GridNeg 19 BIAS1 c1_g10 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g10 c1_g8 c1_g9 (checkGridWF_sound 19 c1_g10 c1_wf_10) c1_sp_10 c1_neg_8 c1_neg_9
private theorem c1_neg_11 : GridNeg 19 BIAS1 c1_g11 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g11 c1_g11_r1 c1_r1_11
    (gridNeg_of_rot_eq 19 BIAS1 c1_g11_r1 c1_g11_r2 c1_r2_11
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g11_r2 c1_g7 c1_g10 (checkGridWF_sound 19 c1_g11_r2 c1_wf_11_r2) c1_sp_11 c1_neg_7 c1_neg_10))
private theorem c1_neg_13 : GridNeg 19 BIAS1 c1_g13 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g13 c1_g13_r1 c1_r1_13
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g13_r1 c1_g11 c1_g12 (checkGridWF_sound 19 c1_g13_r1 c1_wf_13_r1) c1_sp_13 c1_neg_11 c1_neg_12)
private theorem c1_neg_14 : GridNeg 19 BIAS1 c1_g14 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g14 c1_g14_r1 c1_r1_14
    (gridNeg_of_rot_eq 19 BIAS1 c1_g14_r1 c1_g14_r2 c1_r2_14
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g14_r2 c1_g6 c1_g13 (checkGridWF_sound 19 c1_g14_r2 c1_wf_14_r2) c1_sp_14 c1_neg_6 c1_neg_13))
private theorem c1_neg_16 : GridNeg 19 BIAS1 c1_g16 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g16 c1_g14 c1_g15 (checkGridWF_sound 19 c1_g16 c1_wf_16) c1_sp_16 c1_neg_14 c1_neg_15
private theorem c1_neg_18 : GridNeg 19 BIAS1 c1_g18 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g18 c1_g18_r1 c1_r1_18
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g18_r1 c1_g16 c1_g17 (checkGridWF_sound 19 c1_g18_r1 c1_wf_18_r1) c1_sp_18 c1_neg_16 c1_neg_17)
private theorem c1_neg_19 : GridNeg 19 BIAS1 c1_g19 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g19 c1_g5 c1_g18 (checkGridWF_sound 19 c1_g19 c1_wf_19) c1_sp_19 c1_neg_5 c1_neg_18
private theorem c1_neg_20 : GridNeg 19 BIAS1 c1_g20 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g20 c1_g20_r1 c1_r1_20
    (gridNeg_of_rot_eq 19 BIAS1 c1_g20_r1 c1_g20_r2 c1_r2_20
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g20_r2 c1_g4 c1_g19 (checkGridWF_sound 19 c1_g20_r2 c1_wf_20_r2) c1_sp_20 c1_neg_4 c1_neg_19))
private theorem c1_neg_23 : GridNeg 19 BIAS1 c1_g23 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g23 c1_g23_r1 c1_r1_23
    (gridNeg_of_rot_eq 19 BIAS1 c1_g23_r1 c1_g23_r2 c1_r2_23
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g23_r2 c1_g21 c1_g22 (checkGridWF_sound 19 c1_g23_r2 c1_wf_23_r2) c1_sp_23 c1_neg_21 c1_neg_22))
private theorem c1_neg_27 : GridNeg 19 BIAS1 c1_g27 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g27 c1_g27_r1 c1_r1_27
    (gridNeg_of_rot_eq 19 BIAS1 c1_g27_r1 c1_g27_r2 c1_r2_27
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g27_r2 c1_g25 c1_g26 (checkGridWF_sound 19 c1_g27_r2 c1_wf_27_r2) c1_sp_27 c1_neg_25 c1_neg_26))
private theorem c1_neg_30 : GridNeg 19 BIAS1 c1_g30 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g30 c1_g30_r1 c1_r1_30
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g30_r1 c1_g28 c1_g29 (checkGridWF_sound 19 c1_g30_r1 c1_wf_30_r1) c1_sp_30 c1_neg_28 c1_neg_29)
private theorem c1_neg_31 : GridNeg 19 BIAS1 c1_g31 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g31 c1_g27 c1_g30 (checkGridWF_sound 19 c1_g31 c1_wf_31) c1_sp_31 c1_neg_27 c1_neg_30
private theorem c1_neg_32 : GridNeg 19 BIAS1 c1_g32 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g32 c1_g24 c1_g31 (checkGridWF_sound 19 c1_g32 c1_wf_32) c1_sp_32 c1_neg_24 c1_neg_31
private theorem c1_neg_33 : GridNeg 19 BIAS1 c1_g33 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g33 c1_g23 c1_g32 (checkGridWF_sound 19 c1_g33 c1_wf_33) c1_sp_33 c1_neg_23 c1_neg_32
private theorem c1_neg_36 : GridNeg 19 BIAS1 c1_g36 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g36 c1_g36_r1 c1_r1_36
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g36_r1 c1_g34 c1_g35 (checkGridWF_sound 19 c1_g36_r1 c1_wf_36_r1) c1_sp_36 c1_neg_34 c1_neg_35)
private theorem c1_neg_40 : GridNeg 19 BIAS1 c1_g40 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g40 c1_g38 c1_g39 (checkGridWF_sound 19 c1_g40 c1_wf_40) c1_sp_40 c1_neg_38 c1_neg_39
private theorem c1_neg_41 : GridNeg 19 BIAS1 c1_g41 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g41 c1_g37 c1_g40 (checkGridWF_sound 19 c1_g41 c1_wf_41) c1_sp_41 c1_neg_37 c1_neg_40
private theorem c1_neg_43 : GridNeg 19 BIAS1 c1_g43 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g43 c1_g43_r1 c1_r1_43
    (gridNeg_of_rot_eq 19 BIAS1 c1_g43_r1 c1_g43_r2 c1_r2_43
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g43_r2 c1_g41 c1_g42 (checkGridWF_sound 19 c1_g43_r2 c1_wf_43_r2) c1_sp_43 c1_neg_41 c1_neg_42))
private theorem c1_neg_48 : GridNeg 19 BIAS1 c1_g48 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g48 c1_g46 c1_g47 (checkGridWF_sound 19 c1_g48 c1_wf_48) c1_sp_48 c1_neg_46 c1_neg_47
private theorem c1_neg_49 : GridNeg 19 BIAS1 c1_g49 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g49 c1_g45 c1_g48 (checkGridWF_sound 19 c1_g49 c1_wf_49) c1_sp_49 c1_neg_45 c1_neg_48
private theorem c1_neg_51 : GridNeg 19 BIAS1 c1_g51 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g51 c1_g49 c1_g50 (checkGridWF_sound 19 c1_g51 c1_wf_51) c1_sp_51 c1_neg_49 c1_neg_50
private theorem c1_neg_55 : GridNeg 19 BIAS1 c1_g55 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g55 c1_g53 c1_g54 (checkGridWF_sound 19 c1_g55 c1_wf_55) c1_sp_55 c1_neg_53 c1_neg_54
private theorem c1_neg_57 : GridNeg 19 BIAS1 c1_g57 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g57 c1_g57_r1 c1_r1_57
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g57_r1 c1_g55 c1_g56 (checkGridWF_sound 19 c1_g57_r1 c1_wf_57_r1) c1_sp_57 c1_neg_55 c1_neg_56)
private theorem c1_neg_58 : GridNeg 19 BIAS1 c1_g58 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g58 c1_g52 c1_g57 (checkGridWF_sound 19 c1_g58 c1_wf_58) c1_sp_58 c1_neg_52 c1_neg_57
private theorem c1_neg_60 : GridNeg 19 BIAS1 c1_g60 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g60 c1_g58 c1_g59 (checkGridWF_sound 19 c1_g60 c1_wf_60) c1_sp_60 c1_neg_58 c1_neg_59
private theorem c1_neg_61 : GridNeg 19 BIAS1 c1_g61 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g61 c1_g51 c1_g60 (checkGridWF_sound 19 c1_g61 c1_wf_61) c1_sp_61 c1_neg_51 c1_neg_60
private theorem c1_neg_62 : GridNeg 19 BIAS1 c1_g62 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g62 c1_g62_r1 c1_r1_62
    (gridNeg_of_rot_eq 19 BIAS1 c1_g62_r1 c1_g62_r2 c1_r2_62
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g62_r2 c1_g44 c1_g61 (checkGridWF_sound 19 c1_g62_r2 c1_wf_62_r2) c1_sp_62 c1_neg_44 c1_neg_61))
private theorem c1_neg_64 : GridNeg 19 BIAS1 c1_g64 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g64 c1_g64_r1 c1_r1_64
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g64_r1 c1_g62 c1_g63 (checkGridWF_sound 19 c1_g64_r1 c1_wf_64_r1) c1_sp_64 c1_neg_62 c1_neg_63)
private theorem c1_neg_65 : GridNeg 19 BIAS1 c1_g65 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g65 c1_g65_r1 c1_r1_65
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g65_r1 c1_g43 c1_g64 (checkGridWF_sound 19 c1_g65_r1 c1_wf_65_r1) c1_sp_65 c1_neg_43 c1_neg_64)
private theorem c1_neg_66 : GridNeg 19 BIAS1 c1_g66 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g66 c1_g36 c1_g65 (checkGridWF_sound 19 c1_g66 c1_wf_66) c1_sp_66 c1_neg_36 c1_neg_65
private theorem c1_neg_67 : GridNeg 19 BIAS1 c1_g67 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g67 c1_g67_r1 c1_r1_67
    (gridNeg_of_rot_eq 19 BIAS1 c1_g67_r1 c1_g67_r2 c1_r2_67
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g67_r2 c1_g33 c1_g66 (checkGridWF_sound 19 c1_g67_r2 c1_wf_67_r2) c1_sp_67 c1_neg_33 c1_neg_66))
private theorem c1_neg_73 : GridNeg 19 BIAS1 c1_g73 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g73 c1_g71 c1_g72 (checkGridWF_sound 19 c1_g73 c1_wf_73) c1_sp_73 c1_neg_71 c1_neg_72
private theorem c1_neg_74 : GridNeg 19 BIAS1 c1_g74 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g74 c1_g70 c1_g73 (checkGridWF_sound 19 c1_g74 c1_wf_74) c1_sp_74 c1_neg_70 c1_neg_73
private theorem c1_neg_75 : GridNeg 19 BIAS1 c1_g75 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g75 c1_g69 c1_g74 (checkGridWF_sound 19 c1_g75 c1_wf_75) c1_sp_75 c1_neg_69 c1_neg_74
private theorem c1_neg_77 : GridNeg 19 BIAS1 c1_g77 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g77 c1_g77_r1 c1_r1_77
    (gridNeg_of_rot_eq 19 BIAS1 c1_g77_r1 c1_g77_r2 c1_r2_77
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g77_r2 c1_g75 c1_g76 (checkGridWF_sound 19 c1_g77_r2 c1_wf_77_r2) c1_sp_77 c1_neg_75 c1_neg_76))
private theorem c1_neg_78 : GridNeg 19 BIAS1 c1_g78 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g78 c1_g68 c1_g77 (checkGridWF_sound 19 c1_g78 c1_wf_78) c1_sp_78 c1_neg_68 c1_neg_77
private theorem c1_neg_82 : GridNeg 19 BIAS1 c1_g82 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g82 c1_g80 c1_g81 (checkGridWF_sound 19 c1_g82 c1_wf_82) c1_sp_82 c1_neg_80 c1_neg_81
private theorem c1_neg_83 : GridNeg 19 BIAS1 c1_g83 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g83 c1_g83_r1 c1_r1_83
    (gridNeg_of_rot_eq 19 BIAS1 c1_g83_r1 c1_g83_r2 c1_r2_83
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g83_r2 c1_g79 c1_g82 (checkGridWF_sound 19 c1_g83_r2 c1_wf_83_r2) c1_sp_83 c1_neg_79 c1_neg_82))
private theorem c1_neg_86 : GridNeg 19 BIAS1 c1_g86 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g86 c1_g86_r1 c1_r1_86
    (gridNeg_of_rot_eq 19 BIAS1 c1_g86_r1 c1_g86_r2 c1_r2_86
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g86_r2 c1_g84 c1_g85 (checkGridWF_sound 19 c1_g86_r2 c1_wf_86_r2) c1_sp_86 c1_neg_84 c1_neg_85))
private theorem c1_neg_87 : GridNeg 19 BIAS1 c1_g87 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g87 c1_g83 c1_g86 (checkGridWF_sound 19 c1_g87 c1_wf_87) c1_sp_87 c1_neg_83 c1_neg_86
private theorem c1_neg_89 : GridNeg 19 BIAS1 c1_g89 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g89 c1_g87 c1_g88 (checkGridWF_sound 19 c1_g89 c1_wf_89) c1_sp_89 c1_neg_87 c1_neg_88
private theorem c1_neg_91 : GridNeg 19 BIAS1 c1_g91 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g91 c1_g89 c1_g90 (checkGridWF_sound 19 c1_g91 c1_wf_91) c1_sp_91 c1_neg_89 c1_neg_90
private theorem c1_neg_93 : GridNeg 19 BIAS1 c1_g93 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g93 c1_g91 c1_g92 (checkGridWF_sound 19 c1_g93 c1_wf_93) c1_sp_93 c1_neg_91 c1_neg_92
private theorem c1_neg_95 : GridNeg 19 BIAS1 c1_g95 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g95 c1_g93 c1_g94 (checkGridWF_sound 19 c1_g95 c1_wf_95) c1_sp_95 c1_neg_93 c1_neg_94
private theorem c1_neg_100 : GridNeg 19 BIAS1 c1_g100 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g100 c1_g98 c1_g99 (checkGridWF_sound 19 c1_g100 c1_wf_100) c1_sp_100 c1_neg_98 c1_neg_99
private theorem c1_neg_101 : GridNeg 19 BIAS1 c1_g101 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g101 c1_g97 c1_g100 (checkGridWF_sound 19 c1_g101 c1_wf_101) c1_sp_101 c1_neg_97 c1_neg_100
private theorem c1_neg_102 : GridNeg 19 BIAS1 c1_g102 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g102 c1_g96 c1_g101 (checkGridWF_sound 19 c1_g102 c1_wf_102) c1_sp_102 c1_neg_96 c1_neg_101
private theorem c1_neg_103 : GridNeg 19 BIAS1 c1_g103 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g103 c1_g103_r1 c1_r1_103
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g103_r1 c1_g95 c1_g102 (checkGridWF_sound 19 c1_g103_r1 c1_wf_103_r1) c1_sp_103 c1_neg_95 c1_neg_102)
private theorem c1_neg_104 : GridNeg 19 BIAS1 c1_g104 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g104 c1_g104_r1 c1_r1_104
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g104_r1 c1_g78 c1_g103 (checkGridWF_sound 19 c1_g104_r1 c1_wf_104_r1) c1_sp_104 c1_neg_78 c1_neg_103)
private theorem c1_neg_105 : GridNeg 19 BIAS1 c1_g105 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g105 c1_g105_r1 c1_r1_105
    (gridNeg_of_rot_eq 19 BIAS1 c1_g105_r1 c1_g105_r2 c1_r2_105
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g105_r2 c1_g67 c1_g104 (checkGridWF_sound 19 c1_g105_r2 c1_wf_105_r2) c1_sp_105 c1_neg_67 c1_neg_104))
private theorem c1_neg_106 : GridNeg 19 BIAS1 c1_g106 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g106 c1_g20 c1_g105 (checkGridWF_sound 19 c1_g106 c1_wf_106) c1_sp_106 c1_neg_20 c1_neg_105
private theorem c1_neg_114 : GridNeg 19 BIAS1 c1_g114 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g114 c1_g114_r1 c1_r1_114
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g114_r1 c1_g112 c1_g113 (checkGridWF_sound 19 c1_g114_r1 c1_wf_114_r1) c1_sp_114 c1_neg_112 c1_neg_113)
private theorem c1_neg_115 : GridNeg 19 BIAS1 c1_g115 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g115 c1_g111 c1_g114 (checkGridWF_sound 19 c1_g115 c1_wf_115) c1_sp_115 c1_neg_111 c1_neg_114
private theorem c1_neg_116 : GridNeg 19 BIAS1 c1_g116 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g116 c1_g110 c1_g115 (checkGridWF_sound 19 c1_g116 c1_wf_116) c1_sp_116 c1_neg_110 c1_neg_115
private theorem c1_neg_119 : GridNeg 19 BIAS1 c1_g119 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g119 c1_g119_r1 c1_r1_119
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g119_r1 c1_g117 c1_g118 (checkGridWF_sound 19 c1_g119_r1 c1_wf_119_r1) c1_sp_119 c1_neg_117 c1_neg_118)
private theorem c1_neg_120 : GridNeg 19 BIAS1 c1_g120 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g120 c1_g116 c1_g119 (checkGridWF_sound 19 c1_g120 c1_wf_120) c1_sp_120 c1_neg_116 c1_neg_119
private theorem c1_neg_121 : GridNeg 19 BIAS1 c1_g121 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g121 c1_g121_r1 c1_r1_121
    (gridNeg_of_rot_eq 19 BIAS1 c1_g121_r1 c1_g121_r2 c1_r2_121
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g121_r2 c1_g109 c1_g120 (checkGridWF_sound 19 c1_g121_r2 c1_wf_121_r2) c1_sp_121 c1_neg_109 c1_neg_120))
private theorem c1_neg_123 : GridNeg 19 BIAS1 c1_g123 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g123 c1_g123_r1 c1_r1_123
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g123_r1 c1_g121 c1_g122 (checkGridWF_sound 19 c1_g123_r1 c1_wf_123_r1) c1_sp_123 c1_neg_121 c1_neg_122)
private theorem c1_neg_124 : GridNeg 19 BIAS1 c1_g124 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g124 c1_g124_r1 c1_r1_124
    (gridNeg_of_rot_eq 19 BIAS1 c1_g124_r1 c1_g124_r2 c1_r2_124
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g124_r2 c1_g108 c1_g123 (checkGridWF_sound 19 c1_g124_r2 c1_wf_124_r2) c1_sp_124 c1_neg_108 c1_neg_123))
private theorem c1_neg_126 : GridNeg 19 BIAS1 c1_g126 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g126 c1_g126_r1 c1_r1_126
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g126_r1 c1_g124 c1_g125 (checkGridWF_sound 19 c1_g126_r1 c1_wf_126_r1) c1_sp_126 c1_neg_124 c1_neg_125)
private theorem c1_neg_127 : GridNeg 19 BIAS1 c1_g127 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g127 c1_g127_r1 c1_r1_127
    (gridNeg_of_rot_eq 19 BIAS1 c1_g127_r1 c1_g127_r2 c1_r2_127
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g127_r2 c1_g107 c1_g126 (checkGridWF_sound 19 c1_g127_r2 c1_wf_127_r2) c1_sp_127 c1_neg_107 c1_neg_126))
private theorem c1_neg_129 : GridNeg 19 BIAS1 c1_g129 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g129 c1_g127 c1_g128 (checkGridWF_sound 19 c1_g129 c1_wf_129) c1_sp_129 c1_neg_127 c1_neg_128
private theorem c1_neg_134 : GridNeg 19 BIAS1 c1_g134 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g134 c1_g134_r1 c1_r1_134
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g134_r1 c1_g132 c1_g133 (checkGridWF_sound 19 c1_g134_r1 c1_wf_134_r1) c1_sp_134 c1_neg_132 c1_neg_133)
private theorem c1_neg_135 : GridNeg 19 BIAS1 c1_g135 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g135 c1_g131 c1_g134 (checkGridWF_sound 19 c1_g135 c1_wf_135) c1_sp_135 c1_neg_131 c1_neg_134
private theorem c1_neg_137 : GridNeg 19 BIAS1 c1_g137 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g137 c1_g135 c1_g136 (checkGridWF_sound 19 c1_g137 c1_wf_137) c1_sp_137 c1_neg_135 c1_neg_136
private theorem c1_neg_138 : GridNeg 19 BIAS1 c1_g138 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g138 c1_g138_r1 c1_r1_138
    (gridNeg_of_rot_eq 19 BIAS1 c1_g138_r1 c1_g138_r2 c1_r2_138
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g138_r2 c1_g130 c1_g137 (checkGridWF_sound 19 c1_g138_r2 c1_wf_138_r2) c1_sp_138 c1_neg_130 c1_neg_137))
private theorem c1_neg_140 : GridNeg 19 BIAS1 c1_g140 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g140 c1_g138 c1_g139 (checkGridWF_sound 19 c1_g140 c1_wf_140) c1_sp_140 c1_neg_138 c1_neg_139
private theorem c1_neg_141 : GridNeg 19 BIAS1 c1_g141 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g141 c1_g129 c1_g140 (checkGridWF_sound 19 c1_g141 c1_wf_141) c1_sp_141 c1_neg_129 c1_neg_140
private theorem c1_neg_143 : GridNeg 19 BIAS1 c1_g143 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g143 c1_g143_r1 c1_r1_143
    (gridNeg_of_rot_eq 19 BIAS1 c1_g143_r1 c1_g143_r2 c1_r2_143
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g143_r2 c1_g141 c1_g142 (checkGridWF_sound 19 c1_g143_r2 c1_wf_143_r2) c1_sp_143 c1_neg_141 c1_neg_142))
private theorem c1_neg_145 : GridNeg 19 BIAS1 c1_g145 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g145 c1_g143 c1_g144 (checkGridWF_sound 19 c1_g145 c1_wf_145) c1_sp_145 c1_neg_143 c1_neg_144
private theorem c1_neg_148 : GridNeg 19 BIAS1 c1_g148 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g148 c1_g146 c1_g147 (checkGridWF_sound 19 c1_g148 c1_wf_148) c1_sp_148 c1_neg_146 c1_neg_147
private theorem c1_neg_153 : GridNeg 19 BIAS1 c1_g153 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g153 c1_g151 c1_g152 (checkGridWF_sound 19 c1_g153 c1_wf_153) c1_sp_153 c1_neg_151 c1_neg_152
private theorem c1_neg_154 : GridNeg 19 BIAS1 c1_g154 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g154 c1_g154_r1 c1_r1_154
    (gridNeg_of_rot_eq 19 BIAS1 c1_g154_r1 c1_g154_r2 c1_r2_154
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g154_r2 c1_g150 c1_g153 (checkGridWF_sound 19 c1_g154_r2 c1_wf_154_r2) c1_sp_154 c1_neg_150 c1_neg_153))
private theorem c1_neg_156 : GridNeg 19 BIAS1 c1_g156 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g156 c1_g154 c1_g155 (checkGridWF_sound 19 c1_g156 c1_wf_156) c1_sp_156 c1_neg_154 c1_neg_155
private theorem c1_neg_158 : GridNeg 19 BIAS1 c1_g158 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g158 c1_g156 c1_g157 (checkGridWF_sound 19 c1_g158 c1_wf_158) c1_sp_158 c1_neg_156 c1_neg_157
private theorem c1_neg_160 : GridNeg 19 BIAS1 c1_g160 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g160 c1_g158 c1_g159 (checkGridWF_sound 19 c1_g160 c1_wf_160) c1_sp_160 c1_neg_158 c1_neg_159
private theorem c1_neg_162 : GridNeg 19 BIAS1 c1_g162 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g162 c1_g162_r1 c1_r1_162
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g162_r1 c1_g160 c1_g161 (checkGridWF_sound 19 c1_g162_r1 c1_wf_162_r1) c1_sp_162 c1_neg_160 c1_neg_161)
private theorem c1_neg_163 : GridNeg 19 BIAS1 c1_g163 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g163 c1_g163_r1 c1_r1_163
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g163_r1 c1_g149 c1_g162 (checkGridWF_sound 19 c1_g163_r1 c1_wf_163_r1) c1_sp_163 c1_neg_149 c1_neg_162)
private theorem c1_neg_164 : GridNeg 19 BIAS1 c1_g164 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g164 c1_g164_r1 c1_r1_164
    (gridNeg_of_rot_eq 19 BIAS1 c1_g164_r1 c1_g164_r2 c1_r2_164
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g164_r2 c1_g148 c1_g163 (checkGridWF_sound 19 c1_g164_r2 c1_wf_164_r2) c1_sp_164 c1_neg_148 c1_neg_163))
private theorem c1_neg_167 : GridNeg 19 BIAS1 c1_g167 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g167 c1_g165 c1_g166 (checkGridWF_sound 19 c1_g167 c1_wf_167) c1_sp_167 c1_neg_165 c1_neg_166
private theorem c1_neg_169 : GridNeg 19 BIAS1 c1_g169 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g169 c1_g169_r1 c1_r1_169
    (gridNeg_of_rot_eq 19 BIAS1 c1_g169_r1 c1_g169_r2 c1_r2_169
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g169_r2 c1_g167 c1_g168 (checkGridWF_sound 19 c1_g169_r2 c1_wf_169_r2) c1_sp_169 c1_neg_167 c1_neg_168))
private theorem c1_neg_171 : GridNeg 19 BIAS1 c1_g171 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g171 c1_g171_r1 c1_r1_171
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g171_r1 c1_g169 c1_g170 (checkGridWF_sound 19 c1_g171_r1 c1_wf_171_r1) c1_sp_171 c1_neg_169 c1_neg_170)
private theorem c1_neg_173 : GridNeg 19 BIAS1 c1_g173 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g173 c1_g171 c1_g172 (checkGridWF_sound 19 c1_g173 c1_wf_173) c1_sp_173 c1_neg_171 c1_neg_172
private theorem c1_neg_174 : GridNeg 19 BIAS1 c1_g174 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g174 c1_g174_r1 c1_r1_174
    (gridNeg_of_rot_eq 19 BIAS1 c1_g174_r1 c1_g174_r2 c1_r2_174
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g174_r2 c1_g164 c1_g173 (checkGridWF_sound 19 c1_g174_r2 c1_wf_174_r2) c1_sp_174 c1_neg_164 c1_neg_173))
private theorem c1_neg_178 : GridNeg 19 BIAS1 c1_g178 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g178 c1_g178_r1 c1_r1_178
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g178_r1 c1_g176 c1_g177 (checkGridWF_sound 19 c1_g178_r1 c1_wf_178_r1) c1_sp_178 c1_neg_176 c1_neg_177)
private theorem c1_neg_179 : GridNeg 19 BIAS1 c1_g179 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g179 c1_g179_r1 c1_r1_179
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g179_r1 c1_g175 c1_g178 (checkGridWF_sound 19 c1_g179_r1 c1_wf_179_r1) c1_sp_179 c1_neg_175 c1_neg_178)
private theorem c1_neg_180 : GridNeg 19 BIAS1 c1_g180 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g180 c1_g174 c1_g179 (checkGridWF_sound 19 c1_g180 c1_wf_180) c1_sp_180 c1_neg_174 c1_neg_179
private theorem c1_neg_184 : GridNeg 19 BIAS1 c1_g184 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g184 c1_g184_r1 c1_r1_184
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g184_r1 c1_g182 c1_g183 (checkGridWF_sound 19 c1_g184_r1 c1_wf_184_r1) c1_sp_184 c1_neg_182 c1_neg_183)
private theorem c1_neg_185 : GridNeg 19 BIAS1 c1_g185 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g185 c1_g185_r1 c1_r1_185
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g185_r1 c1_g181 c1_g184 (checkGridWF_sound 19 c1_g185_r1 c1_wf_185_r1) c1_sp_185 c1_neg_181 c1_neg_184)
private theorem c1_neg_186 : GridNeg 19 BIAS1 c1_g186 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g186 c1_g180 c1_g185 (checkGridWF_sound 19 c1_g186 c1_wf_186) c1_sp_186 c1_neg_180 c1_neg_185
private theorem c1_neg_189 : GridNeg 19 BIAS1 c1_g189 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g189 c1_g187 c1_g188 (checkGridWF_sound 19 c1_g189 c1_wf_189) c1_sp_189 c1_neg_187 c1_neg_188
private theorem c1_neg_191 : GridNeg 19 BIAS1 c1_g191 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g191 c1_g191_r1 c1_r1_191
    (gridNeg_of_rot_eq 19 BIAS1 c1_g191_r1 c1_g191_r2 c1_r2_191
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g191_r2 c1_g189 c1_g190 (checkGridWF_sound 19 c1_g191_r2 c1_wf_191_r2) c1_sp_191 c1_neg_189 c1_neg_190))
private theorem c1_neg_193 : GridNeg 19 BIAS1 c1_g193 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g193 c1_g193_r1 c1_r1_193
    (gridNeg_of_rot_eq 19 BIAS1 c1_g193_r1 c1_g193_r2 c1_r2_193
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g193_r2 c1_g191 c1_g192 (checkGridWF_sound 19 c1_g193_r2 c1_wf_193_r2) c1_sp_193 c1_neg_191 c1_neg_192))
private theorem c1_neg_194 : GridNeg 19 BIAS1 c1_g194 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g194 c1_g194_r1 c1_r1_194
    (gridNeg_of_rot_eq 19 BIAS1 c1_g194_r1 c1_g194_r2 c1_r2_194
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g194_r2 c1_g186 c1_g193 (checkGridWF_sound 19 c1_g194_r2 c1_wf_194_r2) c1_sp_194 c1_neg_186 c1_neg_193))
private theorem c1_neg_197 : GridNeg 19 BIAS1 c1_g197 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g197 c1_g197_r1 c1_r1_197
    (gridNeg_of_rot_eq 19 BIAS1 c1_g197_r1 c1_g197_r2 c1_r2_197
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g197_r2 c1_g195 c1_g196 (checkGridWF_sound 19 c1_g197_r2 c1_wf_197_r2) c1_sp_197 c1_neg_195 c1_neg_196))
private theorem c1_neg_199 : GridNeg 19 BIAS1 c1_g199 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g199 c1_g197 c1_g198 (checkGridWF_sound 19 c1_g199 c1_wf_199) c1_sp_199 c1_neg_197 c1_neg_198
private theorem c1_neg_201 : GridNeg 19 BIAS1 c1_g201 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g201 c1_g201_r1 c1_r1_201
    (gridNeg_of_rot_eq 19 BIAS1 c1_g201_r1 c1_g201_r2 c1_r2_201
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g201_r2 c1_g199 c1_g200 (checkGridWF_sound 19 c1_g201_r2 c1_wf_201_r2) c1_sp_201 c1_neg_199 c1_neg_200))
private theorem c1_neg_204 : GridNeg 19 BIAS1 c1_g204 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g204 c1_g204_r1 c1_r1_204
    (gridNeg_of_rot_eq 19 BIAS1 c1_g204_r1 c1_g204_r2 c1_r2_204
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g204_r2 c1_g202 c1_g203 (checkGridWF_sound 19 c1_g204_r2 c1_wf_204_r2) c1_sp_204 c1_neg_202 c1_neg_203))
private theorem c1_neg_206 : GridNeg 19 BIAS1 c1_g206 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g206 c1_g206_r1 c1_r1_206
    (gridNeg_of_rot_eq 19 BIAS1 c1_g206_r1 c1_g206_r2 c1_r2_206
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g206_r2 c1_g204 c1_g205 (checkGridWF_sound 19 c1_g206_r2 c1_wf_206_r2) c1_sp_206 c1_neg_204 c1_neg_205))
private theorem c1_neg_210 : GridNeg 19 BIAS1 c1_g210 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g210 c1_g208 c1_g209 (checkGridWF_sound 19 c1_g210 c1_wf_210) c1_sp_210 c1_neg_208 c1_neg_209
private theorem c1_neg_211 : GridNeg 19 BIAS1 c1_g211 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g211 c1_g211_r1 c1_r1_211
    (gridNeg_of_rot_eq 19 BIAS1 c1_g211_r1 c1_g211_r2 c1_r2_211
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g211_r2 c1_g207 c1_g210 (checkGridWF_sound 19 c1_g211_r2 c1_wf_211_r2) c1_sp_211 c1_neg_207 c1_neg_210))
private theorem c1_neg_212 : GridNeg 19 BIAS1 c1_g212 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g212 c1_g206 c1_g211 (checkGridWF_sound 19 c1_g212 c1_wf_212) c1_sp_212 c1_neg_206 c1_neg_211
private theorem c1_neg_216 : GridNeg 19 BIAS1 c1_g216 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g216 c1_g216_r1 c1_r1_216
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g216_r1 c1_g214 c1_g215 (checkGridWF_sound 19 c1_g216_r1 c1_wf_216_r1) c1_sp_216 c1_neg_214 c1_neg_215)
private theorem c1_neg_217 : GridNeg 19 BIAS1 c1_g217 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g217 c1_g217_r1 c1_r1_217
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g217_r1 c1_g213 c1_g216 (checkGridWF_sound 19 c1_g217_r1 c1_wf_217_r1) c1_sp_217 c1_neg_213 c1_neg_216)
private theorem c1_neg_221 : GridNeg 19 BIAS1 c1_g221 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g221 c1_g221_r1 c1_r1_221
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g221_r1 c1_g219 c1_g220 (checkGridWF_sound 19 c1_g221_r1 c1_wf_221_r1) c1_sp_221 c1_neg_219 c1_neg_220)
private theorem c1_neg_223 : GridNeg 19 BIAS1 c1_g223 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g223 c1_g221 c1_g222 (checkGridWF_sound 19 c1_g223 c1_wf_223) c1_sp_223 c1_neg_221 c1_neg_222
private theorem c1_neg_224 : GridNeg 19 BIAS1 c1_g224 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g224 c1_g224_r1 c1_r1_224
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g224_r1 c1_g218 c1_g223 (checkGridWF_sound 19 c1_g224_r1 c1_wf_224_r1) c1_sp_224 c1_neg_218 c1_neg_223)
private theorem c1_neg_225 : GridNeg 19 BIAS1 c1_g225 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g225 c1_g225_r1 c1_r1_225
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g225_r1 c1_g217 c1_g224 (checkGridWF_sound 19 c1_g225_r1 c1_wf_225_r1) c1_sp_225 c1_neg_217 c1_neg_224)
private theorem c1_neg_226 : GridNeg 19 BIAS1 c1_g226 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g226 c1_g226_r1 c1_r1_226
    (gridNeg_of_rot_eq 19 BIAS1 c1_g226_r1 c1_g226_r2 c1_r2_226
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g226_r2 c1_g212 c1_g225 (checkGridWF_sound 19 c1_g226_r2 c1_wf_226_r2) c1_sp_226 c1_neg_212 c1_neg_225))
private theorem c1_neg_231 : GridNeg 19 BIAS1 c1_g231 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g231 c1_g229 c1_g230 (checkGridWF_sound 19 c1_g231 c1_wf_231) c1_sp_231 c1_neg_229 c1_neg_230
private theorem c1_neg_232 : GridNeg 19 BIAS1 c1_g232 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g232 c1_g228 c1_g231 (checkGridWF_sound 19 c1_g232 c1_wf_232) c1_sp_232 c1_neg_228 c1_neg_231
private theorem c1_neg_234 : GridNeg 19 BIAS1 c1_g234 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g234 c1_g232 c1_g233 (checkGridWF_sound 19 c1_g234 c1_wf_234) c1_sp_234 c1_neg_232 c1_neg_233
private theorem c1_neg_236 : GridNeg 19 BIAS1 c1_g236 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g236 c1_g236_r1 c1_r1_236
    (gridNeg_of_rot_eq 19 BIAS1 c1_g236_r1 c1_g236_r2 c1_r2_236
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g236_r2 c1_g234 c1_g235 (checkGridWF_sound 19 c1_g236_r2 c1_wf_236_r2) c1_sp_236 c1_neg_234 c1_neg_235))
private theorem c1_neg_239 : GridNeg 19 BIAS1 c1_g239 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g239 c1_g239_r1 c1_r1_239
    (gridNeg_of_rot_eq 19 BIAS1 c1_g239_r1 c1_g239_r2 c1_r2_239
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g239_r2 c1_g237 c1_g238 (checkGridWF_sound 19 c1_g239_r2 c1_wf_239_r2) c1_sp_239 c1_neg_237 c1_neg_238))
private theorem c1_neg_241 : GridNeg 19 BIAS1 c1_g241 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g241 c1_g241_r1 c1_r1_241
    (gridNeg_of_rot_eq 19 BIAS1 c1_g241_r1 c1_g241_r2 c1_r2_241
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g241_r2 c1_g239 c1_g240 (checkGridWF_sound 19 c1_g241_r2 c1_wf_241_r2) c1_sp_241 c1_neg_239 c1_neg_240))
private theorem c1_neg_245 : GridNeg 19 BIAS1 c1_g245 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g245 c1_g245_r1 c1_r1_245
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g245_r1 c1_g243 c1_g244 (checkGridWF_sound 19 c1_g245_r1 c1_wf_245_r1) c1_sp_245 c1_neg_243 c1_neg_244)
private theorem c1_neg_248 : GridNeg 19 BIAS1 c1_g248 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g248 c1_g248_r1 c1_r1_248
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g248_r1 c1_g246 c1_g247 (checkGridWF_sound 19 c1_g248_r1 c1_wf_248_r1) c1_sp_248 c1_neg_246 c1_neg_247)
private theorem c1_neg_249 : GridNeg 19 BIAS1 c1_g249 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g249 c1_g245 c1_g248 (checkGridWF_sound 19 c1_g249 c1_wf_249) c1_sp_249 c1_neg_245 c1_neg_248
private theorem c1_neg_250 : GridNeg 19 BIAS1 c1_g250 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g250 c1_g250_r1 c1_r1_250
    (gridNeg_of_rot_eq 19 BIAS1 c1_g250_r1 c1_g250_r2 c1_r2_250
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g250_r2 c1_g242 c1_g249 (checkGridWF_sound 19 c1_g250_r2 c1_wf_250_r2) c1_sp_250 c1_neg_242 c1_neg_249))
private theorem c1_neg_251 : GridNeg 19 BIAS1 c1_g251 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g251 c1_g251_r1 c1_r1_251
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g251_r1 c1_g241 c1_g250 (checkGridWF_sound 19 c1_g251_r1 c1_wf_251_r1) c1_sp_251 c1_neg_241 c1_neg_250)
private theorem c1_neg_253 : GridNeg 19 BIAS1 c1_g253 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g253 c1_g251 c1_g252 (checkGridWF_sound 19 c1_g253 c1_wf_253) c1_sp_253 c1_neg_251 c1_neg_252
private theorem c1_neg_258 : GridNeg 19 BIAS1 c1_g258 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g258 c1_g258_r1 c1_r1_258
    (gridNeg_of_rot_eq 19 BIAS1 c1_g258_r1 c1_g258_r2 c1_r2_258
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g258_r2 c1_g256 c1_g257 (checkGridWF_sound 19 c1_g258_r2 c1_wf_258_r2) c1_sp_258 c1_neg_256 c1_neg_257))
private theorem c1_neg_259 : GridNeg 19 BIAS1 c1_g259 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g259 c1_g255 c1_g258 (checkGridWF_sound 19 c1_g259 c1_wf_259) c1_sp_259 c1_neg_255 c1_neg_258
private theorem c1_neg_260 : GridNeg 19 BIAS1 c1_g260 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g260 c1_g254 c1_g259 (checkGridWF_sound 19 c1_g260 c1_wf_260) c1_sp_260 c1_neg_254 c1_neg_259
private theorem c1_neg_263 : GridNeg 19 BIAS1 c1_g263 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g263 c1_g263_r1 c1_r1_263
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g263_r1 c1_g261 c1_g262 (checkGridWF_sound 19 c1_g263_r1 c1_wf_263_r1) c1_sp_263 c1_neg_261 c1_neg_262)
private theorem c1_neg_265 : GridNeg 19 BIAS1 c1_g265 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g265 c1_g263 c1_g264 (checkGridWF_sound 19 c1_g265 c1_wf_265) c1_sp_265 c1_neg_263 c1_neg_264
private theorem c1_neg_266 : GridNeg 19 BIAS1 c1_g266 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g266 c1_g266_r1 c1_r1_266
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g266_r1 c1_g260 c1_g265 (checkGridWF_sound 19 c1_g266_r1 c1_wf_266_r1) c1_sp_266 c1_neg_260 c1_neg_265)
private theorem c1_neg_267 : GridNeg 19 BIAS1 c1_g267 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g267 c1_g267_r1 c1_r1_267
    (gridNeg_of_rot_eq 19 BIAS1 c1_g267_r1 c1_g267_r2 c1_r2_267
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g267_r2 c1_g253 c1_g266 (checkGridWF_sound 19 c1_g267_r2 c1_wf_267_r2) c1_sp_267 c1_neg_253 c1_neg_266))
private theorem c1_neg_268 : GridNeg 19 BIAS1 c1_g268 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g268 c1_g236 c1_g267 (checkGridWF_sound 19 c1_g268 c1_wf_268) c1_sp_268 c1_neg_236 c1_neg_267
private theorem c1_neg_270 : GridNeg 19 BIAS1 c1_g270 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g270 c1_g270_r1 c1_r1_270
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g270_r1 c1_g268 c1_g269 (checkGridWF_sound 19 c1_g270_r1 c1_wf_270_r1) c1_sp_270 c1_neg_268 c1_neg_269)
private theorem c1_neg_271 : GridNeg 19 BIAS1 c1_g271 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g271 c1_g271_r1 c1_r1_271
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g271_r1 c1_g227 c1_g270 (checkGridWF_sound 19 c1_g271_r1 c1_wf_271_r1) c1_sp_271 c1_neg_227 c1_neg_270)
private theorem c1_neg_272 : GridNeg 19 BIAS1 c1_g272 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g272 c1_g272_r1 c1_r1_272
    (gridNeg_of_rot_eq 19 BIAS1 c1_g272_r1 c1_g272_r2 c1_r2_272
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g272_r2 c1_g226 c1_g271 (checkGridWF_sound 19 c1_g272_r2 c1_wf_272_r2) c1_sp_272 c1_neg_226 c1_neg_271))
private theorem c1_neg_273 : GridNeg 19 BIAS1 c1_g273 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g273 c1_g273_r1 c1_r1_273
    (gridNeg_of_rot_eq 19 BIAS1 c1_g273_r1 c1_g273_r2 c1_r2_273
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g273_r2 c1_g201 c1_g272 (checkGridWF_sound 19 c1_g273_r2 c1_wf_273_r2) c1_sp_273 c1_neg_201 c1_neg_272))
private theorem c1_neg_278 : GridNeg 19 BIAS1 c1_g278 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g278 c1_g278_r1 c1_r1_278
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g278_r1 c1_g276 c1_g277 (checkGridWF_sound 19 c1_g278_r1 c1_wf_278_r1) c1_sp_278 c1_neg_276 c1_neg_277)
private theorem c1_neg_279 : GridNeg 19 BIAS1 c1_g279 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g279 c1_g279_r1 c1_r1_279
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g279_r1 c1_g275 c1_g278 (checkGridWF_sound 19 c1_g279_r1 c1_wf_279_r1) c1_sp_279 c1_neg_275 c1_neg_278)
private theorem c1_neg_280 : GridNeg 19 BIAS1 c1_g280 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g280 c1_g274 c1_g279 (checkGridWF_sound 19 c1_g280 c1_wf_280) c1_sp_280 c1_neg_274 c1_neg_279
private theorem c1_neg_286 : GridNeg 19 BIAS1 c1_g286 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g286 c1_g284 c1_g285 (checkGridWF_sound 19 c1_g286 c1_wf_286) c1_sp_286 c1_neg_284 c1_neg_285
private theorem c1_neg_288 : GridNeg 19 BIAS1 c1_g288 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g288 c1_g288_r1 c1_r1_288
    (gridNeg_of_rot_eq 19 BIAS1 c1_g288_r1 c1_g288_r2 c1_r2_288
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g288_r2 c1_g286 c1_g287 (checkGridWF_sound 19 c1_g288_r2 c1_wf_288_r2) c1_sp_288 c1_neg_286 c1_neg_287))
private theorem c1_neg_290 : GridNeg 19 BIAS1 c1_g290 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g290 c1_g288 c1_g289 (checkGridWF_sound 19 c1_g290 c1_wf_290) c1_sp_290 c1_neg_288 c1_neg_289
private theorem c1_neg_291 : GridNeg 19 BIAS1 c1_g291 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g291 c1_g283 c1_g290 (checkGridWF_sound 19 c1_g291 c1_wf_291) c1_sp_291 c1_neg_283 c1_neg_290
private theorem c1_neg_293 : GridNeg 19 BIAS1 c1_g293 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g293 c1_g293_r1 c1_r1_293
    (gridNeg_of_rot_eq 19 BIAS1 c1_g293_r1 c1_g293_r2 c1_r2_293
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g293_r2 c1_g291 c1_g292 (checkGridWF_sound 19 c1_g293_r2 c1_wf_293_r2) c1_sp_293 c1_neg_291 c1_neg_292))
private theorem c1_neg_297 : GridNeg 19 BIAS1 c1_g297 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g297 c1_g295 c1_g296 (checkGridWF_sound 19 c1_g297 c1_wf_297) c1_sp_297 c1_neg_295 c1_neg_296
private theorem c1_neg_299 : GridNeg 19 BIAS1 c1_g299 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g299 c1_g297 c1_g298 (checkGridWF_sound 19 c1_g299 c1_wf_299) c1_sp_299 c1_neg_297 c1_neg_298
private theorem c1_neg_300 : GridNeg 19 BIAS1 c1_g300 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g300 c1_g294 c1_g299 (checkGridWF_sound 19 c1_g300 c1_wf_300) c1_sp_300 c1_neg_294 c1_neg_299
private theorem c1_neg_302 : GridNeg 19 BIAS1 c1_g302 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g302 c1_g300 c1_g301 (checkGridWF_sound 19 c1_g302 c1_wf_302) c1_sp_302 c1_neg_300 c1_neg_301
private theorem c1_neg_303 : GridNeg 19 BIAS1 c1_g303 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g303 c1_g303_r1 c1_r1_303
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g303_r1 c1_g293 c1_g302 (checkGridWF_sound 19 c1_g303_r1 c1_wf_303_r1) c1_sp_303 c1_neg_293 c1_neg_302)
private theorem c1_neg_304 : GridNeg 19 BIAS1 c1_g304 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g304 c1_g282 c1_g303 (checkGridWF_sound 19 c1_g304 c1_wf_304) c1_sp_304 c1_neg_282 c1_neg_303
private theorem c1_neg_305 : GridNeg 19 BIAS1 c1_g305 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g305 c1_g305_r1 c1_r1_305
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g305_r1 c1_g281 c1_g304 (checkGridWF_sound 19 c1_g305_r1 c1_wf_305_r1) c1_sp_305 c1_neg_281 c1_neg_304)
private theorem c1_neg_306 : GridNeg 19 BIAS1 c1_g306 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g306 c1_g306_r1 c1_r1_306
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g306_r1 c1_g280 c1_g305 (checkGridWF_sound 19 c1_g306_r1 c1_wf_306_r1) c1_sp_306 c1_neg_280 c1_neg_305)
private theorem c1_neg_307 : GridNeg 19 BIAS1 c1_g307 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g307 c1_g307_r1 c1_r1_307
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g307_r1 c1_g273 c1_g306 (checkGridWF_sound 19 c1_g307_r1 c1_wf_307_r1) c1_sp_307 c1_neg_273 c1_neg_306)
private theorem c1_neg_308 : GridNeg 19 BIAS1 c1_g308 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g308 c1_g194 c1_g307 (checkGridWF_sound 19 c1_g308 c1_wf_308) c1_sp_308 c1_neg_194 c1_neg_307
private theorem c1_neg_312 : GridNeg 19 BIAS1 c1_g312 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g312 c1_g312_r1 c1_r1_312
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g312_r1 c1_g310 c1_g311 (checkGridWF_sound 19 c1_g312_r1 c1_wf_312_r1) c1_sp_312 c1_neg_310 c1_neg_311)
private theorem c1_neg_314 : GridNeg 19 BIAS1 c1_g314 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g314 c1_g314_r1 c1_r1_314
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g314_r1 c1_g312 c1_g313 (checkGridWF_sound 19 c1_g314_r1 c1_wf_314_r1) c1_sp_314 c1_neg_312 c1_neg_313)
private theorem c1_neg_316 : GridNeg 19 BIAS1 c1_g316 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g316 c1_g314 c1_g315 (checkGridWF_sound 19 c1_g316 c1_wf_316) c1_sp_316 c1_neg_314 c1_neg_315
private theorem c1_neg_318 : GridNeg 19 BIAS1 c1_g318 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g318 c1_g316 c1_g317 (checkGridWF_sound 19 c1_g318 c1_wf_318) c1_sp_318 c1_neg_316 c1_neg_317
private theorem c1_neg_320 : GridNeg 19 BIAS1 c1_g320 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g320 c1_g320_r1 c1_r1_320
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g320_r1 c1_g318 c1_g319 (checkGridWF_sound 19 c1_g320_r1 c1_wf_320_r1) c1_sp_320 c1_neg_318 c1_neg_319)
private theorem c1_neg_321 : GridNeg 19 BIAS1 c1_g321 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g321 c1_g321_r1 c1_r1_321
    (gridNeg_of_rot_eq 19 BIAS1 c1_g321_r1 c1_g321_r2 c1_r2_321
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g321_r2 c1_g309 c1_g320 (checkGridWF_sound 19 c1_g321_r2 c1_wf_321_r2) c1_sp_321 c1_neg_309 c1_neg_320))
private theorem c1_neg_323 : GridNeg 19 BIAS1 c1_g323 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g323 c1_g323_r1 c1_r1_323
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g323_r1 c1_g321 c1_g322 (checkGridWF_sound 19 c1_g323_r1 c1_wf_323_r1) c1_sp_323 c1_neg_321 c1_neg_322)
private theorem c1_neg_325 : GridNeg 19 BIAS1 c1_g325 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g325 c1_g323 c1_g324 (checkGridWF_sound 19 c1_g325 c1_wf_325) c1_sp_325 c1_neg_323 c1_neg_324
private theorem c1_neg_327 : GridNeg 19 BIAS1 c1_g327 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g327 c1_g325 c1_g326 (checkGridWF_sound 19 c1_g327 c1_wf_327) c1_sp_327 c1_neg_325 c1_neg_326
private theorem c1_neg_329 : GridNeg 19 BIAS1 c1_g329 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g329 c1_g329_r1 c1_r1_329
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g329_r1 c1_g327 c1_g328 (checkGridWF_sound 19 c1_g329_r1 c1_wf_329_r1) c1_sp_329 c1_neg_327 c1_neg_328)
private theorem c1_neg_333 : GridNeg 19 BIAS1 c1_g333 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g333 c1_g333_r1 c1_r1_333
    (gridNeg_of_rot_eq 19 BIAS1 c1_g333_r1 c1_g333_r2 c1_r2_333
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g333_r2 c1_g331 c1_g332 (checkGridWF_sound 19 c1_g333_r2 c1_wf_333_r2) c1_sp_333 c1_neg_331 c1_neg_332))
private theorem c1_neg_334 : GridNeg 19 BIAS1 c1_g334 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g334 c1_g330 c1_g333 (checkGridWF_sound 19 c1_g334 c1_wf_334) c1_sp_334 c1_neg_330 c1_neg_333
private theorem c1_neg_338 : GridNeg 19 BIAS1 c1_g338 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g338 c1_g336 c1_g337 (checkGridWF_sound 19 c1_g338 c1_wf_338) c1_sp_338 c1_neg_336 c1_neg_337
private theorem c1_neg_340 : GridNeg 19 BIAS1 c1_g340 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g340 c1_g340_r1 c1_r1_340
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g340_r1 c1_g338 c1_g339 (checkGridWF_sound 19 c1_g340_r1 c1_wf_340_r1) c1_sp_340 c1_neg_338 c1_neg_339)
private theorem c1_neg_341 : GridNeg 19 BIAS1 c1_g341 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g341 c1_g341_r1 c1_r1_341
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g341_r1 c1_g335 c1_g340 (checkGridWF_sound 19 c1_g341_r1 c1_wf_341_r1) c1_sp_341 c1_neg_335 c1_neg_340)
private theorem c1_neg_346 : GridNeg 19 BIAS1 c1_g346 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g346 c1_g344 c1_g345 (checkGridWF_sound 19 c1_g346 c1_wf_346) c1_sp_346 c1_neg_344 c1_neg_345
private theorem c1_neg_347 : GridNeg 19 BIAS1 c1_g347 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g347 c1_g343 c1_g346 (checkGridWF_sound 19 c1_g347 c1_wf_347) c1_sp_347 c1_neg_343 c1_neg_346
private theorem c1_neg_349 : GridNeg 19 BIAS1 c1_g349 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g349 c1_g349_r1 c1_r1_349
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g349_r1 c1_g347 c1_g348 (checkGridWF_sound 19 c1_g349_r1 c1_wf_349_r1) c1_sp_349 c1_neg_347 c1_neg_348)
private theorem c1_neg_350 : GridNeg 19 BIAS1 c1_g350 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g350 c1_g350_r1 c1_r1_350
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g350_r1 c1_g342 c1_g349 (checkGridWF_sound 19 c1_g350_r1 c1_wf_350_r1) c1_sp_350 c1_neg_342 c1_neg_349)
private theorem c1_neg_351 : GridNeg 19 BIAS1 c1_g351 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g351 c1_g351_r1 c1_r1_351
    (gridNeg_of_rot_eq 19 BIAS1 c1_g351_r1 c1_g351_r2 c1_r2_351
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g351_r2 c1_g341 c1_g350 (checkGridWF_sound 19 c1_g351_r2 c1_wf_351_r2) c1_sp_351 c1_neg_341 c1_neg_350))
private theorem c1_neg_352 : GridNeg 19 BIAS1 c1_g352 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g352 c1_g352_r1 c1_r1_352
    (gridNeg_of_rot_eq 19 BIAS1 c1_g352_r1 c1_g352_r2 c1_r2_352
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g352_r2 c1_g334 c1_g351 (checkGridWF_sound 19 c1_g352_r2 c1_wf_352_r2) c1_sp_352 c1_neg_334 c1_neg_351))
private theorem c1_neg_358 : GridNeg 19 BIAS1 c1_g358 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g358 c1_g358_r1 c1_r1_358
    (gridNeg_of_rot_eq 19 BIAS1 c1_g358_r1 c1_g358_r2 c1_r2_358
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g358_r2 c1_g356 c1_g357 (checkGridWF_sound 19 c1_g358_r2 c1_wf_358_r2) c1_sp_358 c1_neg_356 c1_neg_357))
private theorem c1_neg_359 : GridNeg 19 BIAS1 c1_g359 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g359 c1_g359_r1 c1_r1_359
    (gridNeg_of_rot_eq 19 BIAS1 c1_g359_r1 c1_g359_r2 c1_r2_359
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g359_r2 c1_g355 c1_g358 (checkGridWF_sound 19 c1_g359_r2 c1_wf_359_r2) c1_sp_359 c1_neg_355 c1_neg_358))
private theorem c1_neg_360 : GridNeg 19 BIAS1 c1_g360 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g360 c1_g354 c1_g359 (checkGridWF_sound 19 c1_g360 c1_wf_360) c1_sp_360 c1_neg_354 c1_neg_359
private theorem c1_neg_361 : GridNeg 19 BIAS1 c1_g361 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g361 c1_g361_r1 c1_r1_361
    (gridNeg_of_rot_eq 19 BIAS1 c1_g361_r1 c1_g361_r2 c1_r2_361
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g361_r2 c1_g353 c1_g360 (checkGridWF_sound 19 c1_g361_r2 c1_wf_361_r2) c1_sp_361 c1_neg_353 c1_neg_360))
private theorem c1_neg_363 : GridNeg 19 BIAS1 c1_g363 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g363 c1_g363_r1 c1_r1_363
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g363_r1 c1_g361 c1_g362 (checkGridWF_sound 19 c1_g363_r1 c1_wf_363_r1) c1_sp_363 c1_neg_361 c1_neg_362)
private theorem c1_neg_365 : GridNeg 19 BIAS1 c1_g365 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g365 c1_g365_r1 c1_r1_365
    (gridNeg_of_rot_eq 19 BIAS1 c1_g365_r1 c1_g365_r2 c1_r2_365
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g365_r2 c1_g363 c1_g364 (checkGridWF_sound 19 c1_g365_r2 c1_wf_365_r2) c1_sp_365 c1_neg_363 c1_neg_364))
private theorem c1_neg_368 : GridNeg 19 BIAS1 c1_g368 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g368 c1_g368_r1 c1_r1_368
    (gridNeg_of_rot_eq 19 BIAS1 c1_g368_r1 c1_g368_r2 c1_r2_368
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g368_r2 c1_g366 c1_g367 (checkGridWF_sound 19 c1_g368_r2 c1_wf_368_r2) c1_sp_368 c1_neg_366 c1_neg_367))
private theorem c1_neg_370 : GridNeg 19 BIAS1 c1_g370 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g370 c1_g370_r1 c1_r1_370
    (gridNeg_of_rot_eq 19 BIAS1 c1_g370_r1 c1_g370_r2 c1_r2_370
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g370_r2 c1_g368 c1_g369 (checkGridWF_sound 19 c1_g370_r2 c1_wf_370_r2) c1_sp_370 c1_neg_368 c1_neg_369))
private theorem c1_neg_371 : GridNeg 19 BIAS1 c1_g371 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g371 c1_g365 c1_g370 (checkGridWF_sound 19 c1_g371 c1_wf_371) c1_sp_371 c1_neg_365 c1_neg_370
private theorem c1_neg_374 : GridNeg 19 BIAS1 c1_g374 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g374 c1_g372 c1_g373 (checkGridWF_sound 19 c1_g374 c1_wf_374) c1_sp_374 c1_neg_372 c1_neg_373
private theorem c1_neg_375 : GridNeg 19 BIAS1 c1_g375 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g375 c1_g371 c1_g374 (checkGridWF_sound 19 c1_g375 c1_wf_375) c1_sp_375 c1_neg_371 c1_neg_374
private theorem c1_neg_379 : GridNeg 19 BIAS1 c1_g379 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g379 c1_g379_r1 c1_r1_379
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g379_r1 c1_g377 c1_g378 (checkGridWF_sound 19 c1_g379_r1 c1_wf_379_r1) c1_sp_379 c1_neg_377 c1_neg_378)
private theorem c1_neg_380 : GridNeg 19 BIAS1 c1_g380 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g380 c1_g376 c1_g379 (checkGridWF_sound 19 c1_g380 c1_wf_380) c1_sp_380 c1_neg_376 c1_neg_379
private theorem c1_neg_381 : GridNeg 19 BIAS1 c1_g381 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g381 c1_g381_r1 c1_r1_381
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g381_r1 c1_g375 c1_g380 (checkGridWF_sound 19 c1_g381_r1 c1_wf_381_r1) c1_sp_381 c1_neg_375 c1_neg_380)
private theorem c1_neg_382 : GridNeg 19 BIAS1 c1_g382 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g382 c1_g382_r1 c1_r1_382
    (gridNeg_of_rot_eq 19 BIAS1 c1_g382_r1 c1_g382_r2 c1_r2_382
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g382_r2 c1_g352 c1_g381 (checkGridWF_sound 19 c1_g382_r2 c1_wf_382_r2) c1_sp_382 c1_neg_352 c1_neg_381))
private theorem c1_neg_388 : GridNeg 19 BIAS1 c1_g388 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g388 c1_g386 c1_g387 (checkGridWF_sound 19 c1_g388 c1_wf_388) c1_sp_388 c1_neg_386 c1_neg_387
private theorem c1_neg_390 : GridNeg 19 BIAS1 c1_g390 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g390 c1_g388 c1_g389 (checkGridWF_sound 19 c1_g390 c1_wf_390) c1_sp_390 c1_neg_388 c1_neg_389
private theorem c1_neg_391 : GridNeg 19 BIAS1 c1_g391 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g391 c1_g391_r1 c1_r1_391
    (gridNeg_of_rot_eq 19 BIAS1 c1_g391_r1 c1_g391_r2 c1_r2_391
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g391_r2 c1_g385 c1_g390 (checkGridWF_sound 19 c1_g391_r2 c1_wf_391_r2) c1_sp_391 c1_neg_385 c1_neg_390))
private theorem c1_neg_397 : GridNeg 19 BIAS1 c1_g397 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g397 c1_g397_r1 c1_r1_397
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g397_r1 c1_g395 c1_g396 (checkGridWF_sound 19 c1_g397_r1 c1_wf_397_r1) c1_sp_397 c1_neg_395 c1_neg_396)
private theorem c1_neg_398 : GridNeg 19 BIAS1 c1_g398 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g398 c1_g398_r1 c1_r1_398
    (gridNeg_of_rot_eq 19 BIAS1 c1_g398_r1 c1_g398_r2 c1_r2_398
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g398_r2 c1_g394 c1_g397 (checkGridWF_sound 19 c1_g398_r2 c1_wf_398_r2) c1_sp_398 c1_neg_394 c1_neg_397))
private theorem c1_neg_401 : GridNeg 19 BIAS1 c1_g401 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g401 c1_g401_r1 c1_r1_401
    (gridNeg_of_rot_eq 19 BIAS1 c1_g401_r1 c1_g401_r2 c1_r2_401
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g401_r2 c1_g399 c1_g400 (checkGridWF_sound 19 c1_g401_r2 c1_wf_401_r2) c1_sp_401 c1_neg_399 c1_neg_400))
private theorem c1_neg_402 : GridNeg 19 BIAS1 c1_g402 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g402 c1_g398 c1_g401 (checkGridWF_sound 19 c1_g402 c1_wf_402) c1_sp_402 c1_neg_398 c1_neg_401
private theorem c1_neg_404 : GridNeg 19 BIAS1 c1_g404 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g404 c1_g404_r1 c1_r1_404
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g404_r1 c1_g402 c1_g403 (checkGridWF_sound 19 c1_g404_r1 c1_wf_404_r1) c1_sp_404 c1_neg_402 c1_neg_403)
private theorem c1_neg_405 : GridNeg 19 BIAS1 c1_g405 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g405 c1_g405_r1 c1_r1_405
    (gridNeg_of_rot_eq 19 BIAS1 c1_g405_r1 c1_g405_r2 c1_r2_405
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g405_r2 c1_g393 c1_g404 (checkGridWF_sound 19 c1_g405_r2 c1_wf_405_r2) c1_sp_405 c1_neg_393 c1_neg_404))
private theorem c1_neg_406 : GridNeg 19 BIAS1 c1_g406 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g406 c1_g392 c1_g405 (checkGridWF_sound 19 c1_g406 c1_wf_406) c1_sp_406 c1_neg_392 c1_neg_405
private theorem c1_neg_407 : GridNeg 19 BIAS1 c1_g407 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g407 c1_g391 c1_g406 (checkGridWF_sound 19 c1_g407 c1_wf_407) c1_sp_407 c1_neg_391 c1_neg_406
private theorem c1_neg_409 : GridNeg 19 BIAS1 c1_g409 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g409 c1_g409_r1 c1_r1_409
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g409_r1 c1_g407 c1_g408 (checkGridWF_sound 19 c1_g409_r1 c1_wf_409_r1) c1_sp_409 c1_neg_407 c1_neg_408)
private theorem c1_neg_410 : GridNeg 19 BIAS1 c1_g410 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g410 c1_g410_r1 c1_r1_410
    (gridNeg_of_rot_eq 19 BIAS1 c1_g410_r1 c1_g410_r2 c1_r2_410
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g410_r2 c1_g384 c1_g409 (checkGridWF_sound 19 c1_g410_r2 c1_wf_410_r2) c1_sp_410 c1_neg_384 c1_neg_409))
private theorem c1_neg_412 : GridNeg 19 BIAS1 c1_g412 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g412 c1_g412_r1 c1_r1_412
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g412_r1 c1_g410 c1_g411 (checkGridWF_sound 19 c1_g412_r1 c1_wf_412_r1) c1_sp_412 c1_neg_410 c1_neg_411)
private theorem c1_neg_413 : GridNeg 19 BIAS1 c1_g413 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g413 c1_g413_r1 c1_r1_413
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g413_r1 c1_g383 c1_g412 (checkGridWF_sound 19 c1_g413_r1 c1_wf_413_r1) c1_sp_413 c1_neg_383 c1_neg_412)
private theorem c1_neg_414 : GridNeg 19 BIAS1 c1_g414 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g414 c1_g414_r1 c1_r1_414
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g414_r1 c1_g382 c1_g413 (checkGridWF_sound 19 c1_g414_r1 c1_wf_414_r1) c1_sp_414 c1_neg_382 c1_neg_413)
private theorem c1_neg_419 : GridNeg 19 BIAS1 c1_g419 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g419 c1_g417 c1_g418 (checkGridWF_sound 19 c1_g419 c1_wf_419) c1_sp_419 c1_neg_417 c1_neg_418
private theorem c1_neg_421 : GridNeg 19 BIAS1 c1_g421 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g421 c1_g419 c1_g420 (checkGridWF_sound 19 c1_g421 c1_wf_421) c1_sp_421 c1_neg_419 c1_neg_420
private theorem c1_neg_422 : GridNeg 19 BIAS1 c1_g422 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g422 c1_g422_r1 c1_r1_422
    (gridNeg_of_rot_eq 19 BIAS1 c1_g422_r1 c1_g422_r2 c1_r2_422
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g422_r2 c1_g416 c1_g421 (checkGridWF_sound 19 c1_g422_r2 c1_wf_422_r2) c1_sp_422 c1_neg_416 c1_neg_421))
private theorem c1_neg_424 : GridNeg 19 BIAS1 c1_g424 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g424 c1_g424_r1 c1_r1_424
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g424_r1 c1_g422 c1_g423 (checkGridWF_sound 19 c1_g424_r1 c1_wf_424_r1) c1_sp_424 c1_neg_422 c1_neg_423)
private theorem c1_neg_425 : GridNeg 19 BIAS1 c1_g425 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g425 c1_g425_r1 c1_r1_425
    (gridNeg_of_rot_eq 19 BIAS1 c1_g425_r1 c1_g425_r2 c1_r2_425
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g425_r2 c1_g415 c1_g424 (checkGridWF_sound 19 c1_g425_r2 c1_wf_425_r2) c1_sp_425 c1_neg_415 c1_neg_424))
private theorem c1_neg_426 : GridNeg 19 BIAS1 c1_g426 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g426 c1_g414 c1_g425 (checkGridWF_sound 19 c1_g426 c1_wf_426) c1_sp_426 c1_neg_414 c1_neg_425
private theorem c1_neg_430 : GridNeg 19 BIAS1 c1_g430 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g430 c1_g430_r1 c1_r1_430
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g430_r1 c1_g428 c1_g429 (checkGridWF_sound 19 c1_g430_r1 c1_wf_430_r1) c1_sp_430 c1_neg_428 c1_neg_429)
private theorem c1_neg_432 : GridNeg 19 BIAS1 c1_g432 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g432 c1_g430 c1_g431 (checkGridWF_sound 19 c1_g432 c1_wf_432) c1_sp_432 c1_neg_430 c1_neg_431
private theorem c1_neg_433 : GridNeg 19 BIAS1 c1_g433 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g433 c1_g433_r1 c1_r1_433
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g433_r1 c1_g427 c1_g432 (checkGridWF_sound 19 c1_g433_r1 c1_wf_433_r1) c1_sp_433 c1_neg_427 c1_neg_432)
private theorem c1_neg_435 : GridNeg 19 BIAS1 c1_g435 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g435 c1_g433 c1_g434 (checkGridWF_sound 19 c1_g435 c1_wf_435) c1_sp_435 c1_neg_433 c1_neg_434
private theorem c1_neg_436 : GridNeg 19 BIAS1 c1_g436 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g436 c1_g436_r1 c1_r1_436
    (gridNeg_of_splitE0_eq 19 BIAS1 c1_g436_r1 c1_g426 c1_g435 (checkGridWF_sound 19 c1_g436_r1 c1_wf_436_r1) c1_sp_436 c1_neg_426 c1_neg_435)
private theorem c1_neg_437 : GridNeg 19 BIAS1 c1_g437 :=
  gridNeg_of_splitE0_eq 19 BIAS1 c1_g437 c1_g329 c1_g436 (checkGridWF_sound 19 c1_g437 c1_wf_437) c1_sp_437 c1_neg_329 c1_neg_436
private theorem c1_neg_438 : GridNeg 19 BIAS1 c1_g438 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g438 c1_g308 c1_g437 (checkGridWF_sound 19 c1_g438 c1_wf_438) c1_sp_438 c1_neg_308 c1_neg_437
private theorem c1_neg_439 : GridNeg 19 BIAS1 c1_g439 :=
  gridNeg_of_rot_eq 19 BIAS1 c1_g439 c1_g439_r1 c1_r1_439
    (gridNeg_of_rot_eq 19 BIAS1 c1_g439_r1 c1_g439_r2 c1_r2_439
      (gridNeg_of_splitE0_eq 19 BIAS1 c1_g439_r2 c1_g145 c1_g438 (checkGridWF_sound 19 c1_g439_r2 c1_wf_439_r2) c1_sp_439 c1_neg_145 c1_neg_438))
private theorem c1_neg_440 : GridNeg 19 BIAS1 c1_g440 :=
  gridNeg_of_splitRad_eq 19 BIAS1 c1_g440 c1_g106 c1_g439 (checkGridWF_sound 19 c1_g440 c1_wf_440) c1_sp_440 c1_neg_106 c1_neg_439

/-- Chart 1 exact negativity theorem: `y0 ≥ y1 ≥ y2 ≥ 0` and `21/10 ≤ y0` implies `P_monom_scaled y0 y1 y2 < 0`. -/
theorem chart1_neg {y0 y1 y2 : ℝ} (hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hcut : (21 : ℝ) / 10 ≤ y0) :
    P_monom_scaled y0 y1 y2 < 0 := by
  have hy0_pos : (0 : ℝ) < y0 := by linarith
  have ht0_pos : (0 : ℝ) < y0 ^ 2 := sq_pos_of_pos hy0_pos
  have ht0_ne : y0 ^ 2 ≠ 0 := ht0_pos.ne'
  have ht0_ge : (441 : ℝ) / 100 ≤ y0 ^ 2 := by nlinarith
  have ht1_le : y1 ^ 2 ≤ y0 ^ 2 := by nlinarith
  have ht2_le : y2 ^ 2 ≤ y1 ^ 2 := by nlinarith
  have ht2_nn : 0 ≤ y2 ^ 2 := sq_nonneg y2
  set v : ℝ := ((441 : ℝ) / 100) / (y0 ^ 2)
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
  have hneg_bern : evalB21 19 BIAS1 c1_g440 p0 p1 p2 u v < 0 :=
    c1_neg_440 p0 p1 p2 u v hp0 hp1 hp2 hp hu_nn (le_of_lt hv_pos) huv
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
      evalB21 19 BIAS1 c1_g440 p0 p1 p2 u v := by
    refine evalB21_ge_of_levels 19 1 BIAS1 S1_NUM S1_DEN (by omega) (by omega) (by unfold S1_DEN; omega)
      levelsChart1Lit hlevels_len c1_g440 (checkGridWF_sound 19 c1_g440 c1_wf_440) ?_
      hp0 hp1 hp2 hu_nn (le_of_lt hv_pos) huv
    intro c t j
    if hc0 : c.val < 5 then
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 0 5 levelsChart1Lit c1_g440
        upper_chart1_0 c.val t.val j.val (Nat.zero_le _) hc0 (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    else if hc1 : c.val < 10 then
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 5 10 levelsChart1Lit c1_g440
        upper_chart1_1 c.val t.val j.val (by omega) hc1 (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    else if hc2 : c.val < 15 then
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 10 15 levelsChart1Lit c1_g440
        upper_chart1_2 c.val t.val j.val (by omega) hc2 (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
    else
      exact checkRootUpperRange_sound 19 1 BIAS1 S1_NUM S1_DEN 15 20 levelsChart1Lit c1_g440
        upper_chart1_3 c.val t.val j.val (by omega) c.isLt (Nat.lt_succ_iff.mp t.isLt) (Nat.lt_succ_iff.mp j.isLt)
  have hsum_eq :
      (∑ d ∈ Finset.range 20, evalHom2D 19 (levelsChart1Lit.getD d []) p0 p1 p2 * v ^ (19 - 1 * d)) =
      (100 * v) ^ 19 * P_monom_scaled y0 y1 y2 := by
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
        (100 * v) ^ 19 * (l.map fun (c, a, b, k) => c.toReal * (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k).sum := by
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
        have hy0_eq : y0 ^ 2 = 441 / (100 * v) := by
          simp only [v]; field_simp [ht0_ne]
        have hy1_eq : y1 ^ 2 = 441 * (y1 ^ 2 / y0 ^ 2) / (100 * v) := by
          simp only [v]; field_simp [ht0_ne]
        have hy2_eq : y2 ^ 2 = 441 * (y2 ^ 2 / y0 ^ 2) / (100 * v) := by
          simp only [v]; field_simp [ht0_ne]
        have hwt : (wtChart1 (a + b + k) : ℝ) = (441 : ℝ) ^ (a + b + k) * (100 : ℝ) ^ (19 - (a + b + k)) := by
          simp only [wtChart1, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h100v : (100 * v) ^ 19 = (100 * v) ^ (19 - (a + b + k)) * (100 * v) ^ (a + b + k) := by
          rw [← pow_add, Nat.sub_add_cancel habk]
        have hne : (100 * v) ≠ 0 := by positivity
        rw [hL1, hL2, hL3, hwt, h100v]
        simp only [one_mul, one_pow, mul_one]
        have h_rhs : (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k =
            (441 : ℝ) ^ (a + b + k) * (y1 ^ 2 / y0 ^ 2) ^ b * (y2 ^ 2 / y0 ^ 2) ^ k / (100 * v) ^ (a + b + k) := by
          rw [hy0_eq, hy1_eq, hy2_eq, div_pow, div_pow, div_pow, mul_pow, mul_pow]
          have hp_sum : (100 * v) ^ (a + b + k) = (100 * v) ^ a * (100 * v) ^ b * (100 * v) ^ k := by
            rw [pow_add, pow_add]
          have hp441 : (441 : ℝ) ^ (a + b + k) = (441 : ℝ) ^ a * (441 : ℝ) ^ b * (441 : ℝ) ^ k := by
            rw [pow_add, pow_add]
          rw [hp_sum, hp441]
          have ha_ne : (100 * v) ^ a ≠ 0 := pow_ne_zero a hne
          have hb_ne : (100 * v) ^ b ≠ 0 := pow_ne_zero b hne
          have hk_ne : (100 * v) ^ k ≠ 0 := pow_ne_zero k hne
          field_simp [ha_ne, hb_ne, hk_ne]; rw [mul_pow, mul_div_assoc, mul_pow]; ring
        have h_rhs_assoc : c.toReal * (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k =
            c.toReal * ((y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k) := by ring
        rw [h_rhs_assoc, h_rhs, mul_pow]
        have habk_ne : (100 * v) ^ (a + b + k) ≠ 0 := pow_ne_zero (a + b + k) hne
        field_simp [habk_ne]
    exact hmul_sum flatMonoms flatMonoms_deg19
  rw [hsum_eq] at hupper
  have hscale_pos : (0 : ℝ) < ((S1_NUM : ℝ) / (S1_DEN : ℝ)) * (100 * v) ^ 19 := by
    unfold S1_NUM S1_DEN; positivity
  have hprod_neg : ((S1_NUM : ℝ) / (S1_DEN : ℝ)) * (100 * v) ^ 19 * P_monom_scaled y0 y1 y2 < 0 := by
    linarith [mul_assoc ((S1_NUM : ℝ) / (S1_DEN : ℝ)) ((100 * v) ^ 19) (P_monom_scaled y0 y1 y2)]
  nlinarith

end Tet
