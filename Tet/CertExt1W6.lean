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
public import Tet.CertExt1Grids11
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_5 : checkGridWF 19 c1_g5 = true := rfl
def c1_t5 : BernTree := (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 (.splitRad (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg) .leafNeg)) .leafNeg)))) .leafNeg))))) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_5 : checkBernTreeFast 19 BIAS1 c1_t5 c1_g5 = true := rfl
theorem c1_neg_5 : GridNeg 19 BIAS1 c1_g5 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t5 c1_g5 (checkGridWF_sound 19 c1_g5 c1_wf_5) c1_ok_5

theorem c1_wf_21 : checkGridWF 19 c1_g21 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_21 : radSplitGridNat c1_g21 = (c1_g19, c1_g20) := rfl

theorem c1_wf_37 : checkGridWF 19 c1_g37 = true := rfl
theorem c1_r1_37 : rotGridNat 19 c1_g37 = c1_g37_r1 := rfl
theorem c1_r2_37 : rotGridNat 19 c1_g37_r1 = c1_g37_r2 := rfl
theorem c1_wf_37_r2 : checkGridWF 19 c1_g37_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_37 : angSplitGridFast c1_g37_r2 = (c1_g7, c1_g36) := rfl

theorem c1_wf_53 : checkGridWF 19 c1_g53 = true := rfl
def c1_t53 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_53 : checkBernTreeFast 19 BIAS1 c1_t53 c1_g53 = true := rfl
theorem c1_neg_53 : GridNeg 19 BIAS1 c1_g53 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t53 c1_g53 (checkGridWF_sound 19 c1_g53 c1_wf_53) c1_ok_53

theorem c1_wf_69 : checkGridWF 19 c1_g69 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_69 : angSplitGridFast c1_g69 = (c1_g67, c1_g68) := rfl

theorem c1_wf_85 : checkGridWF 19 c1_g85 = true := rfl
def c1_t85 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_85 : checkBernTreeFast 19 BIAS1 c1_t85 c1_g85 = true := rfl
theorem c1_neg_85 : GridNeg 19 BIAS1 c1_g85 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t85 c1_g85 (checkGridWF_sound 19 c1_g85 c1_wf_85) c1_ok_85

theorem c1_wf_101 : checkGridWF 19 c1_g101 = true := rfl
def c1_t101 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_101 : checkBernTreeFast 19 BIAS1 c1_t101 c1_g101 = true := rfl
theorem c1_neg_101 : GridNeg 19 BIAS1 c1_g101 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t101 c1_g101 (checkGridWF_sound 19 c1_g101 c1_wf_101) c1_ok_101

theorem c1_wf_117 : checkGridWF 19 c1_g117 = true := rfl
theorem c1_r1_117 : rotGridNat 19 c1_g117 = c1_g117_r1 := rfl
theorem c1_wf_117_r1 : checkGridWF 19 c1_g117_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_117 : angSplitGridFast c1_g117_r1 = (c1_g115, c1_g116) := rfl

theorem c1_wf_133 : checkGridWF 19 c1_g133 = true := rfl
theorem c1_r1_133 : rotGridNat 19 c1_g133 = c1_g133_r1 := rfl
theorem c1_r2_133 : rotGridNat 19 c1_g133_r1 = c1_g133_r2 := rfl
theorem c1_wf_133_r2 : checkGridWF 19 c1_g133_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_133 : angSplitGridFast c1_g133_r2 = (c1_g131, c1_g132) := rfl

theorem c1_wf_149 : checkGridWF 19 c1_g149 = true := rfl
def c1_t149 : BernTree := (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_149 : checkBernTreeFast 19 BIAS1 c1_t149 c1_g149 = true := rfl
theorem c1_neg_149 : GridNeg 19 BIAS1 c1_g149 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t149 c1_g149 (checkGridWF_sound 19 c1_g149 c1_wf_149) c1_ok_149

theorem c1_wf_165 : checkGridWF 19 c1_g165 = true := rfl
theorem c1_r1_165 : rotGridNat 19 c1_g165 = c1_g165_r1 := rfl
theorem c1_r2_165 : rotGridNat 19 c1_g165_r1 = c1_g165_r2 := rfl
theorem c1_wf_165_r2 : checkGridWF 19 c1_g165_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_165 : angSplitGridFast c1_g165_r2 = (c1_g149, c1_g164) := rfl

theorem c1_wf_181 : checkGridWF 19 c1_g181 = true := rfl
def c1_t181 : BernTree := (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad (.splitRad (.splitRad (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg) .leafNeg) .leafNeg) .leafNeg) .leafNeg))))) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_181 : checkBernTreeFast 19 BIAS1 c1_t181 c1_g181 = true := rfl
theorem c1_neg_181 : GridNeg 19 BIAS1 c1_g181 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t181 c1_g181 (checkGridWF_sound 19 c1_g181 c1_wf_181) c1_ok_181

theorem c1_wf_197 : checkGridWF 19 c1_g197 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_197 : angSplitGridFast c1_g197 = (c1_g195, c1_g196) := rfl

theorem c1_wf_213 : checkGridWF 19 c1_g213 = true := rfl
def c1_t213 : BernTree := (.splitRad .leafNeg (.splitRad .leafNeg (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_213 : checkBernTreeFast 19 BIAS1 c1_t213 c1_g213 = true := rfl
theorem c1_neg_213 : GridNeg 19 BIAS1 c1_g213 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t213 c1_g213 (checkGridWF_sound 19 c1_g213 c1_wf_213) c1_ok_213

theorem c1_wf_229 : checkGridWF 19 c1_g229 = true := rfl
def c1_t229 : BernTree := (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_229 : checkBernTreeFast 19 BIAS1 c1_t229 c1_g229 = true := rfl
theorem c1_neg_229 : GridNeg 19 BIAS1 c1_g229 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t229 c1_g229 (checkGridWF_sound 19 c1_g229 c1_wf_229) c1_ok_229

theorem c1_wf_245 : checkGridWF 19 c1_g245 = true := rfl
def c1_t245 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_245 : checkBernTreeFast 19 BIAS1 c1_t245 c1_g245 = true := rfl
theorem c1_neg_245 : GridNeg 19 BIAS1 c1_g245 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t245 c1_g245 (checkGridWF_sound 19 c1_g245 c1_wf_245) c1_ok_245

theorem c1_wf_261 : checkGridWF 19 c1_g261 = true := rfl
def c1_t261 : BernTree := (.splitRad (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))))) (.splitE0 .leafNeg (.splitE0 (.rot (.splitE0 .leafNeg .leafNeg)) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_261 : checkBernTreeFast 19 BIAS1 c1_t261 c1_g261 = true := rfl
theorem c1_neg_261 : GridNeg 19 BIAS1 c1_g261 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t261 c1_g261 (checkGridWF_sound 19 c1_g261 c1_wf_261) c1_ok_261

theorem c1_wf_277 : checkGridWF 19 c1_g277 = true := rfl
def c1_t277 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg)))) .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_277 : checkBernTreeFast 19 BIAS1 c1_t277 c1_g277 = true := rfl
theorem c1_neg_277 : GridNeg 19 BIAS1 c1_g277 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t277 c1_g277 (checkGridWF_sound 19 c1_g277 c1_wf_277) c1_ok_277

theorem c1_wf_293 : checkGridWF 19 c1_g293 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_293 : radSplitGridNat c1_g293 = (c1_g171, c1_g292) := rfl

end Tet
