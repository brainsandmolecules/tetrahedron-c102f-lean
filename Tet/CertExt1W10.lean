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
public import Tet.CertExt1Grids5
public import Tet.CertExt1Grids7
public import Tet.CertExt1Grids8
public import Tet.CertExt1Grids9
public import Tet.CertExt1Grids11
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids19
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_9 : checkGridWF 19 c1_g9 = true := rfl
def c1_t9 : BernTree := (.splitE0 (.splitRad (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))) .leafNeg))) (.rot (.rot (.splitE0 .leafNeg .leafNeg)))) (.rot (.rot (.splitE0 .leafNeg (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_9 : checkBernTreeFast 19 BIAS1 c1_t9 c1_g9 = true := rfl
theorem c1_neg_9 : GridNeg 19 BIAS1 c1_g9 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t9 c1_g9 (checkGridWF_sound 19 c1_g9 c1_wf_9) c1_ok_9

theorem c1_wf_25 : checkGridWF 19 c1_g25 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_25 : radSplitGridNat c1_g25 = (c1_g23, c1_g24) := rfl

theorem c1_wf_41 : checkGridWF 19 c1_g41 = true := rfl
def c1_t41 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_41 : checkBernTreeFast 19 BIAS1 c1_t41 c1_g41 = true := rfl
theorem c1_neg_41 : GridNeg 19 BIAS1 c1_g41 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t41 c1_g41 (checkGridWF_sound 19 c1_g41 c1_wf_41) c1_ok_41

theorem c1_wf_57 : checkGridWF 19 c1_g57 = true := rfl
def c1_t57 : BernTree := (.splitE0 (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg))) (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg)))))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_57 : checkBernTreeFast 19 BIAS1 c1_t57 c1_g57 = true := rfl
theorem c1_neg_57 : GridNeg 19 BIAS1 c1_g57 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t57 c1_g57 (checkGridWF_sound 19 c1_g57 c1_wf_57) c1_ok_57

theorem c1_wf_73 : checkGridWF 19 c1_g73 = true := rfl
def c1_t73 : BernTree := (.rot (.rot (.splitE0 (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg) (.rot (.splitE0 .leafNeg .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_73 : checkBernTreeFast 19 BIAS1 c1_t73 c1_g73 = true := rfl
theorem c1_neg_73 : GridNeg 19 BIAS1 c1_g73 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t73 c1_g73 (checkGridWF_sound 19 c1_g73 c1_wf_73) c1_ok_73

theorem c1_wf_89 : checkGridWF 19 c1_g89 = true := rfl
theorem c1_r1_89 : rotGridNat 19 c1_g89 = c1_g89_r1 := rfl
theorem c1_wf_89_r1 : checkGridWF 19 c1_g89_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_89 : angSplitGridFast c1_g89_r1 = (c1_g85, c1_g88) := rfl

theorem c1_wf_105 : checkGridWF 19 c1_g105 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_105 : angSplitGridFast c1_g105 = (c1_g103, c1_g104) := rfl

theorem c1_wf_121 : checkGridWF 19 c1_g121 = true := rfl
def c1_t121 : BernTree := (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg) .leafNeg))))) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_121 : checkBernTreeFast 19 BIAS1 c1_t121 c1_g121 = true := rfl
theorem c1_neg_121 : GridNeg 19 BIAS1 c1_g121 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t121 c1_g121 (checkGridWF_sound 19 c1_g121 c1_wf_121) c1_ok_121

theorem c1_wf_137 : checkGridWF 19 c1_g137 = true := rfl
theorem c1_r1_137 : rotGridNat 19 c1_g137 = c1_g137_r1 := rfl
theorem c1_wf_137_r1 : checkGridWF 19 c1_g137_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_137 : angSplitGridFast c1_g137_r1 = (c1_g129, c1_g136) := rfl

theorem c1_wf_153 : checkGridWF 19 c1_g153 = true := rfl
theorem c1_r1_153 : rotGridNat 19 c1_g153 = c1_g153_r1 := rfl
theorem c1_wf_153_r1 : checkGridWF 19 c1_g153_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_153 : angSplitGridFast c1_g153_r1 = (c1_g151, c1_g152) := rfl

theorem c1_wf_169 : checkGridWF 19 c1_g169 = true := rfl
theorem c1_r1_169 : rotGridNat 19 c1_g169 = c1_g169_r1 := rfl
theorem c1_wf_169_r1 : checkGridWF 19 c1_g169_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_169 : angSplitGridFast c1_g169_r1 = (c1_g147, c1_g168) := rfl

theorem c1_wf_185 : checkGridWF 19 c1_g185 = true := rfl
def c1_t185 : BernTree := (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 .leafNeg .leafNeg)) (.rot (.splitE0 (.splitRad (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)) .leafNeg) .leafNeg))))))) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_185 : checkBernTreeFast 19 BIAS1 c1_t185 c1_g185 = true := rfl
theorem c1_neg_185 : GridNeg 19 BIAS1 c1_g185 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t185 c1_g185 (checkGridWF_sound 19 c1_g185 c1_wf_185) c1_ok_185

theorem c1_wf_201 : checkGridWF 19 c1_g201 = true := rfl
theorem c1_r1_201 : rotGridNat 19 c1_g201 = c1_g201_r1 := rfl
theorem c1_wf_201_r1 : checkGridWF 19 c1_g201_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_201 : angSplitGridFast c1_g201_r1 = (c1_g199, c1_g200) := rfl

theorem c1_wf_217 : checkGridWF 19 c1_g217 = true := rfl
def c1_t217 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_217 : checkBernTreeFast 19 BIAS1 c1_t217 c1_g217 = true := rfl
theorem c1_neg_217 : GridNeg 19 BIAS1 c1_g217 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t217 c1_g217 (checkGridWF_sound 19 c1_g217 c1_wf_217) c1_ok_217

theorem c1_wf_233 : checkGridWF 19 c1_g233 = true := rfl
def c1_t233 : BernTree := (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)))) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_233 : checkBernTreeFast 19 BIAS1 c1_t233 c1_g233 = true := rfl
theorem c1_neg_233 : GridNeg 19 BIAS1 c1_g233 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t233 c1_g233 (checkGridWF_sound 19 c1_g233 c1_wf_233) c1_ok_233

theorem c1_wf_249 : checkGridWF 19 c1_g249 = true := rfl
def c1_t249 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_249 : checkBernTreeFast 19 BIAS1 c1_t249 c1_g249 = true := rfl
theorem c1_neg_249 : GridNeg 19 BIAS1 c1_g249 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t249 c1_g249 (checkGridWF_sound 19 c1_g249 c1_wf_249) c1_ok_249

theorem c1_wf_265 : checkGridWF 19 c1_g265 = true := rfl
def c1_t265 : BernTree := (.splitE0 (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_265 : checkBernTreeFast 19 BIAS1 c1_t265 c1_g265 = true := rfl
theorem c1_neg_265 : GridNeg 19 BIAS1 c1_g265 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t265 c1_g265 (checkGridWF_sound 19 c1_g265 c1_wf_265) c1_ok_265

theorem c1_wf_281 : checkGridWF 19 c1_g281 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_281 : angSplitGridFast c1_g281 = (c1_g269, c1_g280) := rfl

end Tet
