/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Tet.BernsteinTree
public import Tet.CertExt1Grids1
public import Tet.CertExt1Grids3
public import Tet.CertExt1Grids4
public import Tet.CertExt1Grids5
public import Tet.CertExt1Grids7
public import Tet.CertExt1Grids8
public import Tet.CertExt1Grids9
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

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_8 : checkGridWF 19 c1_g8 = true := rfl
def c1_t8 : BernTree := (.splitE0 .leafNeg (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))) (.splitRad .leafNeg .leafNeg))))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_8 : checkBernTreeFast 19 BIAS1 c1_t8 c1_g8 = true := rfl
theorem c1_neg_8 : GridNeg 19 BIAS1 c1_g8 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t8 c1_g8 (checkGridWF_sound 19 c1_g8 c1_wf_8) c1_ok_8

theorem c1_wf_24 : checkGridWF 19 c1_g24 = true := rfl
def c1_t24 : BernTree := (.rot (.rot (.splitE0 (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.splitRad .leafNeg (.splitRad .leafNeg .leafNeg))))) .leafNeg)) (.rot (.rot (.splitE0 .leafNeg (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg))))))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_24 : checkBernTreeFast 19 BIAS1 c1_t24 c1_g24 = true := rfl
theorem c1_neg_24 : GridNeg 19 BIAS1 c1_g24 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t24 c1_g24 (checkGridWF_sound 19 c1_g24 c1_wf_24) c1_ok_24

theorem c1_wf_40 : checkGridWF 19 c1_g40 = true := rfl
theorem c1_r1_40 : rotGridNat 19 c1_g40 = c1_g40_r1 := rfl
theorem c1_r2_40 : rotGridNat 19 c1_g40_r1 = c1_g40_r2 := rfl
theorem c1_wf_40_r2 : checkGridWF 19 c1_g40_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_40 : angSplitGridFast c1_g40_r2 = (c1_g38, c1_g39) := rfl

theorem c1_wf_56 : checkGridWF 19 c1_g56 = true := rfl
def c1_t56 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_56 : checkBernTreeFast 19 BIAS1 c1_t56 c1_g56 = true := rfl
theorem c1_neg_56 : GridNeg 19 BIAS1 c1_g56 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t56 c1_g56 (checkGridWF_sound 19 c1_g56 c1_wf_56) c1_ok_56

theorem c1_wf_72 : checkGridWF 19 c1_g72 = true := rfl
def c1_t72 : BernTree := (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg (.splitRad (.splitE0 (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg)) .leafNeg) .leafNeg)))))) .leafNeg))))) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_72 : checkBernTreeFast 19 BIAS1 c1_t72 c1_g72 = true := rfl
theorem c1_neg_72 : GridNeg 19 BIAS1 c1_g72 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t72 c1_g72 (checkGridWF_sound 19 c1_g72 c1_wf_72) c1_ok_72

theorem c1_wf_88 : checkGridWF 19 c1_g88 = true := rfl
theorem c1_r1_88 : rotGridNat 19 c1_g88 = c1_g88_r1 := rfl
theorem c1_wf_88_r1 : checkGridWF 19 c1_g88_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_88 : angSplitGridFast c1_g88_r1 = (c1_g86, c1_g87) := rfl

theorem c1_wf_104 : checkGridWF 19 c1_g104 = true := rfl
def c1_t104 : BernTree := (.splitE0 .leafNeg (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)) (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg)) (.splitRad .leafNeg .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_104 : checkBernTreeFast 19 BIAS1 c1_t104 c1_g104 = true := rfl
theorem c1_neg_104 : GridNeg 19 BIAS1 c1_g104 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t104 c1_g104 (checkGridWF_sound 19 c1_g104 c1_wf_104) c1_ok_104

theorem c1_wf_120 : checkGridWF 19 c1_g120 = true := rfl
def c1_t120 : BernTree := (.splitRad (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))))))) (.rot (.rot (.splitE0 .leafNeg .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_120 : checkBernTreeFast 19 BIAS1 c1_t120 c1_g120 = true := rfl
theorem c1_neg_120 : GridNeg 19 BIAS1 c1_g120 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t120 c1_g120 (checkGridWF_sound 19 c1_g120 c1_wf_120) c1_ok_120

theorem c1_wf_136 : checkGridWF 19 c1_g136 = true := rfl
theorem c1_r1_136 : rotGridNat 19 c1_g136 = c1_g136_r1 := rfl
theorem c1_wf_136_r1 : checkGridWF 19 c1_g136_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_136 : angSplitGridFast c1_g136_r1 = (c1_g134, c1_g135) := rfl

theorem c1_wf_152 : checkGridWF 19 c1_g152 = true := rfl
def c1_t152 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg))))))) (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg)))))) .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_152 : checkBernTreeFast 19 BIAS1 c1_t152 c1_g152 = true := rfl
theorem c1_neg_152 : GridNeg 19 BIAS1 c1_g152 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t152 c1_g152 (checkGridWF_sound 19 c1_g152 c1_wf_152) c1_ok_152

theorem c1_wf_168 : checkGridWF 19 c1_g168 = true := rfl
theorem c1_r1_168 : rotGridNat 19 c1_g168 = c1_g168_r1 := rfl
theorem c1_wf_168_r1 : checkGridWF 19 c1_g168_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_168 : angSplitGridFast c1_g168_r1 = (c1_g166, c1_g167) := rfl

theorem c1_wf_184 : checkGridWF 19 c1_g184 = true := rfl
theorem c1_r1_184 : rotGridNat 19 c1_g184 = c1_g184_r1 := rfl
theorem c1_r2_184 : rotGridNat 19 c1_g184_r1 = c1_g184_r2 := rfl
theorem c1_wf_184_r2 : checkGridWF 19 c1_g184_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_184 : angSplitGridFast c1_g184_r2 = (c1_g180, c1_g183) := rfl

theorem c1_wf_200 : checkGridWF 19 c1_g200 = true := rfl
def c1_t200 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_200 : checkBernTreeFast 19 BIAS1 c1_t200 c1_g200 = true := rfl
theorem c1_neg_200 : GridNeg 19 BIAS1 c1_g200 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t200 c1_g200 (checkGridWF_sound 19 c1_g200 c1_wf_200) c1_ok_200

theorem c1_wf_216 : checkGridWF 19 c1_g216 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_216 : radSplitGridNat c1_g216 = (c1_g214, c1_g215) := rfl

theorem c1_wf_232 : checkGridWF 19 c1_g232 = true := rfl
theorem c1_r1_232 : rotGridNat 19 c1_g232 = c1_g232_r1 := rfl
theorem c1_wf_232_r1 : checkGridWF 19 c1_g232_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_232 : angSplitGridFast c1_g232_r1 = (c1_g230, c1_g231) := rfl

theorem c1_wf_248 : checkGridWF 19 c1_g248 = true := rfl
def c1_t248 : BernTree := (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_248 : checkBernTreeFast 19 BIAS1 c1_t248 c1_g248 = true := rfl
theorem c1_neg_248 : GridNeg 19 BIAS1 c1_g248 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t248 c1_g248 (checkGridWF_sound 19 c1_g248 c1_wf_248) c1_ok_248

theorem c1_wf_264 : checkGridWF 19 c1_g264 = true := rfl
theorem c1_r1_264 : rotGridNat 19 c1_g264 = c1_g264_r1 := rfl
theorem c1_r2_264 : rotGridNat 19 c1_g264_r1 = c1_g264_r2 := rfl
theorem c1_wf_264_r2 : checkGridWF 19 c1_g264_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_264 : angSplitGridFast c1_g264_r2 = (c1_g244, c1_g263) := rfl

theorem c1_wf_280 : checkGridWF 19 c1_g280 = true := rfl
theorem c1_r1_280 : rotGridNat 19 c1_g280 = c1_g280_r1 := rfl
theorem c1_wf_280_r1 : checkGridWF 19 c1_g280_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_280 : angSplitGridFast c1_g280_r1 = (c1_g278, c1_g279) := rfl

end Tet
