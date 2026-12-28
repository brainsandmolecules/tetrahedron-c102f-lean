/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Tet.BernsteinTree
public import Tet.CertExt1Grids1
public import Tet.CertExt1Grids2
public import Tet.CertExt1Grids3
public import Tet.CertExt1Grids4
public import Tet.CertExt1Grids6
public import Tet.CertExt1Grids7
public import Tet.CertExt1Grids8
public import Tet.CertExt1Grids9
public import Tet.CertExt1Grids10
public import Tet.CertExt1Grids11
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids19
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_13 : checkGridWF 19 c1_g13 = true := rfl
def c1_t13 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_13 : checkBernTreeFast 19 BIAS1 c1_t13 c1_g13 = true := rfl
theorem c1_neg_13 : GridNeg 19 BIAS1 c1_g13 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t13 c1_g13 (checkGridWF_sound 19 c1_g13 c1_wf_13) c1_ok_13

theorem c1_wf_29 : checkGridWF 19 c1_g29 = true := rfl
def c1_t29 : BernTree := (.splitRad (.rot (.splitE0 (.splitRad (.rot (.rot (.splitE0 (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))) .leafNeg)) .leafNeg))) (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg)))))) .leafNeg)) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_29 : checkBernTreeFast 19 BIAS1 c1_t29 c1_g29 = true := rfl
theorem c1_neg_29 : GridNeg 19 BIAS1 c1_g29 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t29 c1_g29 (checkGridWF_sound 19 c1_g29 c1_wf_29) c1_ok_29

theorem c1_wf_45 : checkGridWF 19 c1_g45 = true := rfl
def c1_t45 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_45 : checkBernTreeFast 19 BIAS1 c1_t45 c1_g45 = true := rfl
theorem c1_neg_45 : GridNeg 19 BIAS1 c1_g45 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t45 c1_g45 (checkGridWF_sound 19 c1_g45 c1_wf_45) c1_ok_45

theorem c1_wf_61 : checkGridWF 19 c1_g61 = true := rfl
def c1_t61 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_61 : checkBernTreeFast 19 BIAS1 c1_t61 c1_g61 = true := rfl
theorem c1_neg_61 : GridNeg 19 BIAS1 c1_g61 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t61 c1_g61 (checkGridWF_sound 19 c1_g61 c1_wf_61) c1_ok_61

theorem c1_wf_77 : checkGridWF 19 c1_g77 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_77 : radSplitGridNat c1_g77 = (c1_g73, c1_g76) := rfl

theorem c1_wf_93 : checkGridWF 19 c1_g93 = true := rfl
theorem c1_r1_93 : rotGridNat 19 c1_g93 = c1_g93_r1 := rfl
theorem c1_wf_93_r1 : checkGridWF 19 c1_g93_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_93 : angSplitGridFast c1_g93_r1 = (c1_g91, c1_g92) := rfl

theorem c1_wf_109 : checkGridWF 19 c1_g109 = true := rfl
theorem c1_r1_109 : rotGridNat 19 c1_g109 = c1_g109_r1 := rfl
theorem c1_r2_109 : rotGridNat 19 c1_g109_r1 = c1_g109_r2 := rfl
theorem c1_wf_109_r2 : checkGridWF 19 c1_g109_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_109 : angSplitGridFast c1_g109_r2 = (c1_g99, c1_g108) := rfl

theorem c1_wf_125 : checkGridWF 19 c1_g125 = true := rfl
theorem c1_r1_125 : rotGridNat 19 c1_g125 = c1_g125_r1 := rfl
theorem c1_r2_125 : rotGridNat 19 c1_g125_r1 = c1_g125_r2 := rfl
theorem c1_wf_125_r2 : checkGridWF 19 c1_g125_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_125 : angSplitGridFast c1_g125_r2 = (c1_g119, c1_g124) := rfl

theorem c1_wf_141 : checkGridWF 19 c1_g141 = true := rfl
def c1_t141 : BernTree := (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_141 : checkBernTreeFast 19 BIAS1 c1_t141 c1_g141 = true := rfl
theorem c1_neg_141 : GridNeg 19 BIAS1 c1_g141 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t141 c1_g141 (checkGridWF_sound 19 c1_g141 c1_wf_141) c1_ok_141

theorem c1_wf_157 : checkGridWF 19 c1_g157 = true := rfl
def c1_t157 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_157 : checkBernTreeFast 19 BIAS1 c1_t157 c1_g157 = true := rfl
theorem c1_neg_157 : GridNeg 19 BIAS1 c1_g157 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t157 c1_g157 (checkGridWF_sound 19 c1_g157 c1_wf_157) c1_ok_157

theorem c1_wf_173 : checkGridWF 19 c1_g173 = true := rfl
def c1_t173 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_173 : checkBernTreeFast 19 BIAS1 c1_t173 c1_g173 = true := rfl
theorem c1_neg_173 : GridNeg 19 BIAS1 c1_g173 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t173 c1_g173 (checkGridWF_sound 19 c1_g173 c1_wf_173) c1_ok_173

theorem c1_wf_189 : checkGridWF 19 c1_g189 = true := rfl
def c1_t189 : BernTree := (.rot (.splitE0 (.splitE0 .leafNeg (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg))) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_189 : checkBernTreeFast 19 BIAS1 c1_t189 c1_g189 = true := rfl
theorem c1_neg_189 : GridNeg 19 BIAS1 c1_g189 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t189 c1_g189 (checkGridWF_sound 19 c1_g189 c1_wf_189) c1_ok_189

theorem c1_wf_205 : checkGridWF 19 c1_g205 = true := rfl
theorem c1_r1_205 : rotGridNat 19 c1_g205 = c1_g205_r1 := rfl
theorem c1_wf_205_r1 : checkGridWF 19 c1_g205_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_205 : angSplitGridFast c1_g205_r1 = (c1_g203, c1_g204) := rfl

theorem c1_wf_221 : checkGridWF 19 c1_g221 = true := rfl
theorem c1_r1_221 : rotGridNat 19 c1_g221 = c1_g221_r1 := rfl
theorem c1_r2_221 : rotGridNat 19 c1_g221_r1 = c1_g221_r2 := rfl
theorem c1_wf_221_r2 : checkGridWF 19 c1_g221_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_221 : angSplitGridFast c1_g221_r2 = (c1_g179, c1_g220) := rfl

theorem c1_wf_237 : checkGridWF 19 c1_g237 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_237 : angSplitGridFast c1_g237 = (c1_g235, c1_g236) := rfl

theorem c1_wf_253 : checkGridWF 19 c1_g253 = true := rfl
def c1_t253 : BernTree := (.splitE0 (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg))) (.rot (.rot (.splitE0 .leafNeg .leafNeg)))))) (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg .leafNeg))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_253 : checkBernTreeFast 19 BIAS1 c1_t253 c1_g253 = true := rfl
theorem c1_neg_253 : GridNeg 19 BIAS1 c1_g253 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t253 c1_g253 (checkGridWF_sound 19 c1_g253 c1_wf_253) c1_ok_253

theorem c1_wf_269 : checkGridWF 19 c1_g269 = true := rfl
def c1_t269 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_269 : checkBernTreeFast 19 BIAS1 c1_t269 c1_g269 = true := rfl
theorem c1_neg_269 : GridNeg 19 BIAS1 c1_g269 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t269 c1_g269 (checkGridWF_sound 19 c1_g269 c1_wf_269) c1_ok_269

theorem c1_wf_285 : checkGridWF 19 c1_g285 = true := rfl
def c1_t285 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_285 : checkBernTreeFast 19 BIAS1 c1_t285 c1_g285 = true := rfl
theorem c1_neg_285 : GridNeg 19 BIAS1 c1_g285 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t285 c1_g285 (checkGridWF_sound 19 c1_g285 c1_wf_285) c1_ok_285

end Tet
