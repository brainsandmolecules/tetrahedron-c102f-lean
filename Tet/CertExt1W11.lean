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

theorem c1_wf_10 : checkGridWF 19 c1_g10 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_10 : radSplitGridNat c1_g10 = (c1_g8, c1_g9) := rfl

theorem c1_wf_26 : checkGridWF 19 c1_g26 = true := rfl
def c1_t26 : BernTree := (.rot (.splitE0 .leafNeg (.splitRad (.splitRad .leafNeg .leafNeg) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_26 : checkBernTreeFast 19 BIAS1 c1_t26 c1_g26 = true := rfl
theorem c1_neg_26 : GridNeg 19 BIAS1 c1_g26 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t26 c1_g26 (checkGridWF_sound 19 c1_g26 c1_wf_26) c1_ok_26

theorem c1_wf_42 : checkGridWF 19 c1_g42 = true := rfl
def c1_t42 : BernTree := (.splitRad (.rot (.rot (.splitE0 .leafNeg (.splitRad (.splitE0 .leafNeg (.splitRad (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg)) .leafNeg)) .leafNeg)))) (.rot (.rot (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_42 : checkBernTreeFast 19 BIAS1 c1_t42 c1_g42 = true := rfl
theorem c1_neg_42 : GridNeg 19 BIAS1 c1_g42 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t42 c1_g42 (checkGridWF_sound 19 c1_g42 c1_wf_42) c1_ok_42

theorem c1_wf_58 : checkGridWF 19 c1_g58 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_58 : radSplitGridNat c1_g58 = (c1_g56, c1_g57) := rfl

theorem c1_wf_74 : checkGridWF 19 c1_g74 = true := rfl
def c1_t74 : BernTree := (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))))) .leafNeg))))) .leafNeg))))) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_74 : checkBernTreeFast 19 BIAS1 c1_t74 c1_g74 = true := rfl
theorem c1_neg_74 : GridNeg 19 BIAS1 c1_g74 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t74 c1_g74 (checkGridWF_sound 19 c1_g74 c1_wf_74) c1_ok_74

theorem c1_wf_90 : checkGridWF 19 c1_g90 = true := rfl
def c1_t90 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_90 : checkBernTreeFast 19 BIAS1 c1_t90 c1_g90 = true := rfl
theorem c1_neg_90 : GridNeg 19 BIAS1 c1_g90 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t90 c1_g90 (checkGridWF_sound 19 c1_g90 c1_wf_90) c1_ok_90

theorem c1_wf_106 : checkGridWF 19 c1_g106 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_106 : angSplitGridFast c1_g106 = (c1_g102, c1_g105) := rfl

theorem c1_wf_122 : checkGridWF 19 c1_g122 = true := rfl
theorem c1_r1_122 : rotGridNat 19 c1_g122 = c1_g122_r1 := rfl
theorem c1_r2_122 : rotGridNat 19 c1_g122_r1 = c1_g122_r2 := rfl
theorem c1_wf_122_r2 : checkGridWF 19 c1_g122_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_122 : angSplitGridFast c1_g122_r2 = (c1_g120, c1_g121) := rfl

theorem c1_wf_138 : checkGridWF 19 c1_g138 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_138 : angSplitGridFast c1_g138 = (c1_g128, c1_g137) := rfl

theorem c1_wf_154 : checkGridWF 19 c1_g154 = true := rfl
def c1_t154 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_154 : checkBernTreeFast 19 BIAS1 c1_t154 c1_g154 = true := rfl
theorem c1_neg_154 : GridNeg 19 BIAS1 c1_g154 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t154 c1_g154 (checkGridWF_sound 19 c1_g154 c1_wf_154) c1_ok_154

theorem c1_wf_170 : checkGridWF 19 c1_g170 = true := rfl
theorem c1_r1_170 : rotGridNat 19 c1_g170 = c1_g170_r1 := rfl
theorem c1_r2_170 : rotGridNat 19 c1_g170_r1 = c1_g170_r2 := rfl
theorem c1_wf_170_r2 : checkGridWF 19 c1_g170_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_170 : angSplitGridFast c1_g170_r2 = (c1_g138, c1_g169) := rfl

theorem c1_wf_186 : checkGridWF 19 c1_g186 = true := rfl
def c1_t186 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_186 : checkBernTreeFast 19 BIAS1 c1_t186 c1_g186 = true := rfl
theorem c1_neg_186 : GridNeg 19 BIAS1 c1_g186 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t186 c1_g186 (checkGridWF_sound 19 c1_g186 c1_wf_186) c1_ok_186

theorem c1_wf_202 : checkGridWF 19 c1_g202 = true := rfl
theorem c1_r1_202 : rotGridNat 19 c1_g202 = c1_g202_r1 := rfl
theorem c1_wf_202_r1 : checkGridWF 19 c1_g202_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_202 : angSplitGridFast c1_g202_r1 = (c1_g186, c1_g201) := rfl

theorem c1_wf_218 : checkGridWF 19 c1_g218 = true := rfl
theorem c1_r1_218 : rotGridNat 19 c1_g218 = c1_g218_r1 := rfl
theorem c1_wf_218_r1 : checkGridWF 19 c1_g218_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_218 : angSplitGridFast c1_g218_r1 = (c1_g216, c1_g217) := rfl

theorem c1_wf_234 : checkGridWF 19 c1_g234 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_234 : radSplitGridNat c1_g234 = (c1_g232, c1_g233) := rfl

theorem c1_wf_250 : checkGridWF 19 c1_g250 = true := rfl
def c1_t250 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_250 : checkBernTreeFast 19 BIAS1 c1_t250 c1_g250 = true := rfl
theorem c1_neg_250 : GridNeg 19 BIAS1 c1_g250 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t250 c1_g250 (checkGridWF_sound 19 c1_g250 c1_wf_250) c1_ok_250

theorem c1_wf_266 : checkGridWF 19 c1_g266 = true := rfl
theorem c1_r1_266 : rotGridNat 19 c1_g266 = c1_g266_r1 := rfl
theorem c1_r2_266 : rotGridNat 19 c1_g266_r1 = c1_g266_r2 := rfl
theorem c1_wf_266_r2 : checkGridWF 19 c1_g266_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_266 : angSplitGridFast c1_g266_r2 = (c1_g264, c1_g265) := rfl

theorem c1_wf_282 : checkGridWF 19 c1_g282 = true := rfl
def c1_t282 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_282 : checkBernTreeFast 19 BIAS1 c1_t282 c1_g282 = true := rfl
theorem c1_neg_282 : GridNeg 19 BIAS1 c1_g282 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t282 c1_g282 (checkGridWF_sound 19 c1_g282 c1_wf_282) c1_ok_282

end Tet
