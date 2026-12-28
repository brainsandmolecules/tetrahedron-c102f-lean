/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Tet.BernsteinTree
public import Tet.CertExt1Grids1
public import Tet.CertExt1Grids2
public import Tet.CertExt1Grids4
public import Tet.CertExt1Grids5
public import Tet.CertExt1Grids6
public import Tet.CertExt1Grids8
public import Tet.CertExt1Grids9
public import Tet.CertExt1Grids10
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids24

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_7 : checkGridWF 19 c1_g7 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_7 : radSplitGridNat c1_g7 = (c1_g5, c1_g6) := rfl

theorem c1_wf_23 : checkGridWF 19 c1_g23 = true := rfl
def c1_t23 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_23 : checkBernTreeFast 19 BIAS1 c1_t23 c1_g23 = true := rfl
theorem c1_neg_23 : GridNeg 19 BIAS1 c1_g23 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t23 c1_g23 (checkGridWF_sound 19 c1_g23 c1_wf_23) c1_ok_23

theorem c1_wf_39 : checkGridWF 19 c1_g39 = true := rfl
def c1_t39 : BernTree := (.splitRad .leafNeg (.splitRad .leafNeg (.rot (.splitE0 (.splitRad .leafNeg (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg)) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_39 : checkBernTreeFast 19 BIAS1 c1_t39 c1_g39 = true := rfl
theorem c1_neg_39 : GridNeg 19 BIAS1 c1_g39 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t39 c1_g39 (checkGridWF_sound 19 c1_g39 c1_wf_39) c1_ok_39

theorem c1_wf_55 : checkGridWF 19 c1_g55 = true := rfl
def c1_t55 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_55 : checkBernTreeFast 19 BIAS1 c1_t55 c1_g55 = true := rfl
theorem c1_neg_55 : GridNeg 19 BIAS1 c1_g55 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t55 c1_g55 (checkGridWF_sound 19 c1_g55 c1_wf_55) c1_ok_55

theorem c1_wf_71 : checkGridWF 19 c1_g71 = true := rfl
theorem c1_r1_71 : rotGridNat 19 c1_g71 = c1_g71_r1 := rfl
theorem c1_r2_71 : rotGridNat 19 c1_g71_r1 = c1_g71_r2 := rfl
theorem c1_wf_71_r2 : checkGridWF 19 c1_g71_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_71 : angSplitGridFast c1_g71_r2 = (c1_g69, c1_g70) := rfl

theorem c1_wf_87 : checkGridWF 19 c1_g87 = true := rfl
def c1_t87 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg)) (.rot (.splitE0 (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_87 : checkBernTreeFast 19 BIAS1 c1_t87 c1_g87 = true := rfl
theorem c1_neg_87 : GridNeg 19 BIAS1 c1_g87 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t87 c1_g87 (checkGridWF_sound 19 c1_g87 c1_wf_87) c1_ok_87

theorem c1_wf_103 : checkGridWF 19 c1_g103 = true := rfl
def c1_t103 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_103 : checkBernTreeFast 19 BIAS1 c1_t103 c1_g103 = true := rfl
theorem c1_neg_103 : GridNeg 19 BIAS1 c1_g103 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t103 c1_g103 (checkGridWF_sound 19 c1_g103 c1_wf_103) c1_ok_103

theorem c1_wf_119 : checkGridWF 19 c1_g119 = true := rfl
def c1_t119 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_119 : checkBernTreeFast 19 BIAS1 c1_t119 c1_g119 = true := rfl
theorem c1_neg_119 : GridNeg 19 BIAS1 c1_g119 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t119 c1_g119 (checkGridWF_sound 19 c1_g119 c1_wf_119) c1_ok_119

theorem c1_wf_135 : checkGridWF 19 c1_g135 = true := rfl
def c1_t135 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_135 : checkBernTreeFast 19 BIAS1 c1_t135 c1_g135 = true := rfl
theorem c1_neg_135 : GridNeg 19 BIAS1 c1_g135 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t135 c1_g135 (checkGridWF_sound 19 c1_g135 c1_wf_135) c1_ok_135

theorem c1_wf_151 : checkGridWF 19 c1_g151 = true := rfl
def c1_t151 : BernTree := (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_151 : checkBernTreeFast 19 BIAS1 c1_t151 c1_g151 = true := rfl
theorem c1_neg_151 : GridNeg 19 BIAS1 c1_g151 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t151 c1_g151 (checkGridWF_sound 19 c1_g151 c1_wf_151) c1_ok_151

theorem c1_wf_167 : checkGridWF 19 c1_g167 = true := rfl
def c1_t167 : BernTree := (.splitRad (.rot (.splitE0 .leafNeg (.splitRad (.splitE0 .leafNeg .leafNeg) (.splitE0 .leafNeg (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg))))) (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_167 : checkBernTreeFast 19 BIAS1 c1_t167 c1_g167 = true := rfl
theorem c1_neg_167 : GridNeg 19 BIAS1 c1_g167 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t167 c1_g167 (checkGridWF_sound 19 c1_g167 c1_wf_167) c1_ok_167

theorem c1_wf_183 : checkGridWF 19 c1_g183 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_183 : radSplitGridNat c1_g183 = (c1_g181, c1_g182) := rfl

theorem c1_wf_199 : checkGridWF 19 c1_g199 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_199 : radSplitGridNat c1_g199 = (c1_g197, c1_g198) := rfl

theorem c1_wf_215 : checkGridWF 19 c1_g215 = true := rfl
def c1_t215 : BernTree := (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.splitRad (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg)) (.splitE0 .leafNeg .leafNeg)))))) (.splitRad .leafNeg .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_215 : checkBernTreeFast 19 BIAS1 c1_t215 c1_g215 = true := rfl
theorem c1_neg_215 : GridNeg 19 BIAS1 c1_g215 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t215 c1_g215 (checkGridWF_sound 19 c1_g215 c1_wf_215) c1_ok_215

theorem c1_wf_231 : checkGridWF 19 c1_g231 = true := rfl
def c1_t231 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_231 : checkBernTreeFast 19 BIAS1 c1_t231 c1_g231 = true := rfl
theorem c1_neg_231 : GridNeg 19 BIAS1 c1_g231 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t231 c1_g231 (checkGridWF_sound 19 c1_g231 c1_wf_231) c1_ok_231

theorem c1_wf_247 : checkGridWF 19 c1_g247 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_247 : angSplitGridFast c1_g247 = (c1_g245, c1_g246) := rfl

theorem c1_wf_263 : checkGridWF 19 c1_g263 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_263 : radSplitGridNat c1_g263 = (c1_g247, c1_g262) := rfl

theorem c1_wf_279 : checkGridWF 19 c1_g279 = true := rfl
def c1_t279 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_279 : checkBernTreeFast 19 BIAS1 c1_t279 c1_g279 = true := rfl
theorem c1_neg_279 : GridNeg 19 BIAS1 c1_g279 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t279 c1_g279 (checkGridWF_sound 19 c1_g279 c1_wf_279) c1_ok_279

end Tet
