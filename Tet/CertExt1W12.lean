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
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids19
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_11 : checkGridWF 19 c1_g11 = true := rfl
def c1_t11 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_11 : checkBernTreeFast 19 BIAS1 c1_t11 c1_g11 = true := rfl
theorem c1_neg_11 : GridNeg 19 BIAS1 c1_g11 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t11 c1_g11 (checkGridWF_sound 19 c1_g11 c1_wf_11) c1_ok_11

theorem c1_wf_27 : checkGridWF 19 c1_g27 = true := rfl
theorem c1_r1_27 : rotGridNat 19 c1_g27 = c1_g27_r1 := rfl
theorem c1_wf_27_r1 : checkGridWF 19 c1_g27_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_27 : angSplitGridFast c1_g27_r1 = (c1_g25, c1_g26) := rfl

theorem c1_wf_43 : checkGridWF 19 c1_g43 = true := rfl
def c1_t43 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_43 : checkBernTreeFast 19 BIAS1 c1_t43 c1_g43 = true := rfl
theorem c1_neg_43 : GridNeg 19 BIAS1 c1_g43 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t43 c1_g43 (checkGridWF_sound 19 c1_g43 c1_wf_43) c1_ok_43

theorem c1_wf_59 : checkGridWF 19 c1_g59 = true := rfl
def c1_t59 : BernTree := (.splitRad (.splitRad (.rot (.rot (.splitE0 (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))) (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_59 : checkBernTreeFast 19 BIAS1 c1_t59 c1_g59 = true := rfl
theorem c1_neg_59 : GridNeg 19 BIAS1 c1_g59 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t59 c1_g59 (checkGridWF_sound 19 c1_g59 c1_wf_59) c1_ok_59

theorem c1_wf_75 : checkGridWF 19 c1_g75 = true := rfl
def c1_t75 : BernTree := (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg))))) .leafNeg))))) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_75 : checkBernTreeFast 19 BIAS1 c1_t75 c1_g75 = true := rfl
theorem c1_neg_75 : GridNeg 19 BIAS1 c1_g75 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t75 c1_g75 (checkGridWF_sound 19 c1_g75 c1_wf_75) c1_ok_75

theorem c1_wf_91 : checkGridWF 19 c1_g91 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_91 : angSplitGridFast c1_g91 = (c1_g89, c1_g90) := rfl

theorem c1_wf_107 : checkGridWF 19 c1_g107 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_107 : angSplitGridFast c1_g107 = (c1_g101, c1_g106) := rfl

theorem c1_wf_123 : checkGridWF 19 c1_g123 = true := rfl
def c1_t123 : BernTree := (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_123 : checkBernTreeFast 19 BIAS1 c1_t123 c1_g123 = true := rfl
theorem c1_neg_123 : GridNeg 19 BIAS1 c1_g123 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t123 c1_g123 (checkGridWF_sound 19 c1_g123 c1_wf_123) c1_ok_123

theorem c1_wf_139 : checkGridWF 19 c1_g139 = true := rfl
def c1_t139 : BernTree := (.splitRad (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_139 : checkBernTreeFast 19 BIAS1 c1_t139 c1_g139 = true := rfl
theorem c1_neg_139 : GridNeg 19 BIAS1 c1_g139 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t139 c1_g139 (checkGridWF_sound 19 c1_g139 c1_wf_139) c1_ok_139

theorem c1_wf_155 : checkGridWF 19 c1_g155 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_155 : radSplitGridNat c1_g155 = (c1_g153, c1_g154) := rfl

theorem c1_wf_171 : checkGridWF 19 c1_g171 = true := rfl
theorem c1_r1_171 : rotGridNat 19 c1_g171 = c1_g171_r1 := rfl
theorem c1_r2_171 : rotGridNat 19 c1_g171_r1 = c1_g171_r2 := rfl
theorem c1_wf_171_r2 : checkGridWF 19 c1_g171_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_171 : angSplitGridFast c1_g171_r2 = (c1_g79, c1_g170) := rfl

theorem c1_wf_187 : checkGridWF 19 c1_g187 = true := rfl
def c1_t187 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_187 : checkBernTreeFast 19 BIAS1 c1_t187 c1_g187 = true := rfl
theorem c1_neg_187 : GridNeg 19 BIAS1 c1_g187 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t187 c1_g187 (checkGridWF_sound 19 c1_g187 c1_wf_187) c1_ok_187

theorem c1_wf_203 : checkGridWF 19 c1_g203 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_203 : radSplitGridNat c1_g203 = (c1_g185, c1_g202) := rfl

theorem c1_wf_219 : checkGridWF 19 c1_g219 = true := rfl
theorem c1_r1_219 : rotGridNat 19 c1_g219 = c1_g219_r1 := rfl
theorem c1_wf_219_r1 : checkGridWF 19 c1_g219_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_219 : angSplitGridFast c1_g219_r1 = (c1_g213, c1_g218) := rfl

theorem c1_wf_235 : checkGridWF 19 c1_g235 = true := rfl
theorem c1_r1_235 : rotGridNat 19 c1_g235 = c1_g235_r1 := rfl
theorem c1_r2_235 : rotGridNat 19 c1_g235_r1 = c1_g235_r2 := rfl
theorem c1_wf_235_r2 : checkGridWF 19 c1_g235_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_235 : angSplitGridFast c1_g235_r2 = (c1_g229, c1_g234) := rfl

theorem c1_wf_251 : checkGridWF 19 c1_g251 = true := rfl
def c1_t251 : BernTree := (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.rot (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg)))) .leafNeg)))))) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_251 : checkBernTreeFast 19 BIAS1 c1_t251 c1_g251 = true := rfl
theorem c1_neg_251 : GridNeg 19 BIAS1 c1_g251 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t251 c1_g251 (checkGridWF_sound 19 c1_g251 c1_wf_251) c1_ok_251

theorem c1_wf_267 : checkGridWF 19 c1_g267 = true := rfl
def c1_t267 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_267 : checkBernTreeFast 19 BIAS1 c1_t267 c1_g267 = true := rfl
theorem c1_neg_267 : GridNeg 19 BIAS1 c1_g267 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t267 c1_g267 (checkGridWF_sound 19 c1_g267 c1_wf_267) c1_ok_267

theorem c1_wf_283 : checkGridWF 19 c1_g283 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_283 : radSplitGridNat c1_g283 = (c1_g281, c1_g282) := rfl

end Tet
