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
public import Tet.CertExt1Grids6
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
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_11 : checkGridWF 19 c1_g11 = true := rfl
theorem c1_r1_11 : rotGridNat 19 c1_g11 = c1_g11_r1 := rfl
theorem c1_r2_11 : rotGridNat 19 c1_g11_r1 = c1_g11_r2 := rfl
theorem c1_wf_11_r2 : checkGridWF 19 c1_g11_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_11 : angSplitGridFast c1_g11_r2 = (c1_g7, c1_g10) := rfl

theorem c1_wf_27 : checkGridWF 19 c1_g27 = true := rfl
theorem c1_r1_27 : rotGridNat 19 c1_g27 = c1_g27_r1 := rfl
theorem c1_r2_27 : rotGridNat 19 c1_g27_r1 = c1_g27_r2 := rfl
theorem c1_wf_27_r2 : checkGridWF 19 c1_g27_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_27 : angSplitGridFast c1_g27_r2 = (c1_g25, c1_g26) := rfl

theorem c1_wf_43 : checkGridWF 19 c1_g43 = true := rfl
theorem c1_r1_43 : rotGridNat 19 c1_g43 = c1_g43_r1 := rfl
theorem c1_r2_43 : rotGridNat 19 c1_g43_r1 = c1_g43_r2 := rfl
theorem c1_wf_43_r2 : checkGridWF 19 c1_g43_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_43 : angSplitGridFast c1_g43_r2 = (c1_g41, c1_g42) := rfl

theorem c1_wf_59 : checkGridWF 19 c1_g59 = true := rfl
def c1_t59 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_59 : checkBernTreeFast 19 BIAS1 c1_t59 c1_g59 = true := rfl
theorem c1_neg_59 : GridNeg 19 BIAS1 c1_g59 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t59 c1_g59 (checkGridWF_sound 19 c1_g59 c1_wf_59) c1_ok_59

theorem c1_wf_75 : checkGridWF 19 c1_g75 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_75 : radSplitGridNat c1_g75 = (c1_g69, c1_g74) := rfl

theorem c1_wf_91 : checkGridWF 19 c1_g91 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_91 : angSplitGridFast c1_g91 = (c1_g89, c1_g90) := rfl

theorem c1_wf_107 : checkGridWF 19 c1_g107 = true := rfl
def c1_t107 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_107 : checkBernTreeFast 19 BIAS1 c1_t107 c1_g107 = true := rfl
theorem c1_neg_107 : GridNeg 19 BIAS1 c1_g107 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t107 c1_g107 (checkGridWF_sound 19 c1_g107 c1_wf_107) c1_ok_107

theorem c1_wf_123 : checkGridWF 19 c1_g123 = true := rfl
theorem c1_r1_123 : rotGridNat 19 c1_g123 = c1_g123_r1 := rfl
theorem c1_wf_123_r1 : checkGridWF 19 c1_g123_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_123 : angSplitGridFast c1_g123_r1 = (c1_g121, c1_g122) := rfl

theorem c1_wf_139 : checkGridWF 19 c1_g139 = true := rfl
def c1_t139 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_139 : checkBernTreeFast 19 BIAS1 c1_t139 c1_g139 = true := rfl
theorem c1_neg_139 : GridNeg 19 BIAS1 c1_g139 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t139 c1_g139 (checkGridWF_sound 19 c1_g139 c1_wf_139) c1_ok_139

theorem c1_wf_155 : checkGridWF 19 c1_g155 = true := rfl
def c1_t155 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_155 : checkBernTreeFast 19 BIAS1 c1_t155 c1_g155 = true := rfl
theorem c1_neg_155 : GridNeg 19 BIAS1 c1_g155 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t155 c1_g155 (checkGridWF_sound 19 c1_g155 c1_wf_155) c1_ok_155

theorem c1_wf_171 : checkGridWF 19 c1_g171 = true := rfl
theorem c1_r1_171 : rotGridNat 19 c1_g171 = c1_g171_r1 := rfl
theorem c1_wf_171_r1 : checkGridWF 19 c1_g171_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_171 : angSplitGridFast c1_g171_r1 = (c1_g169, c1_g170) := rfl

theorem c1_wf_187 : checkGridWF 19 c1_g187 = true := rfl
def c1_t187 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_187 : checkBernTreeFast 19 BIAS1 c1_t187 c1_g187 = true := rfl
theorem c1_neg_187 : GridNeg 19 BIAS1 c1_g187 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t187 c1_g187 (checkGridWF_sound 19 c1_g187 c1_wf_187) c1_ok_187

theorem c1_wf_203 : checkGridWF 19 c1_g203 = true := rfl
def c1_t203 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_203 : checkBernTreeFast 19 BIAS1 c1_t203 c1_g203 = true := rfl
theorem c1_neg_203 : GridNeg 19 BIAS1 c1_g203 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t203 c1_g203 (checkGridWF_sound 19 c1_g203 c1_wf_203) c1_ok_203

theorem c1_wf_219 : checkGridWF 19 c1_g219 = true := rfl
def c1_t219 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_219 : checkBernTreeFast 19 BIAS1 c1_t219 c1_g219 = true := rfl
theorem c1_neg_219 : GridNeg 19 BIAS1 c1_g219 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t219 c1_g219 (checkGridWF_sound 19 c1_g219 c1_wf_219) c1_ok_219

theorem c1_wf_235 : checkGridWF 19 c1_g235 = true := rfl
def c1_t235 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_235 : checkBernTreeFast 19 BIAS1 c1_t235 c1_g235 = true := rfl
theorem c1_neg_235 : GridNeg 19 BIAS1 c1_g235 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t235 c1_g235 (checkGridWF_sound 19 c1_g235 c1_wf_235) c1_ok_235

theorem c1_wf_251 : checkGridWF 19 c1_g251 = true := rfl
theorem c1_r1_251 : rotGridNat 19 c1_g251 = c1_g251_r1 := rfl
theorem c1_wf_251_r1 : checkGridWF 19 c1_g251_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_251 : angSplitGridFast c1_g251_r1 = (c1_g241, c1_g250) := rfl

theorem c1_wf_267 : checkGridWF 19 c1_g267 = true := rfl
theorem c1_r1_267 : rotGridNat 19 c1_g267 = c1_g267_r1 := rfl
theorem c1_r2_267 : rotGridNat 19 c1_g267_r1 = c1_g267_r2 := rfl
theorem c1_wf_267_r2 : checkGridWF 19 c1_g267_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_267 : angSplitGridFast c1_g267_r2 = (c1_g253, c1_g266) := rfl

theorem c1_wf_283 : checkGridWF 19 c1_g283 = true := rfl
def c1_t283 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_283 : checkBernTreeFast 19 BIAS1 c1_t283 c1_g283 = true := rfl
theorem c1_neg_283 : GridNeg 19 BIAS1 c1_g283 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t283 c1_g283 (checkGridWF_sound 19 c1_g283 c1_wf_283) c1_ok_283

theorem c1_wf_299 : checkGridWF 19 c1_g299 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_299 : angSplitGridFast c1_g299 = (c1_g297, c1_g298) := rfl

theorem c1_wf_315 : checkGridWF 19 c1_g315 = true := rfl
def c1_t315 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_315 : checkBernTreeFast 19 BIAS1 c1_t315 c1_g315 = true := rfl
theorem c1_neg_315 : GridNeg 19 BIAS1 c1_g315 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t315 c1_g315 (checkGridWF_sound 19 c1_g315 c1_wf_315) c1_ok_315

theorem c1_wf_331 : checkGridWF 19 c1_g331 = true := rfl
def c1_t331 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_331 : checkBernTreeFast 19 BIAS1 c1_t331 c1_g331 = true := rfl
theorem c1_neg_331 : GridNeg 19 BIAS1 c1_g331 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t331 c1_g331 (checkGridWF_sound 19 c1_g331 c1_wf_331) c1_ok_331

theorem c1_wf_347 : checkGridWF 19 c1_g347 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_347 : radSplitGridNat c1_g347 = (c1_g343, c1_g346) := rfl

theorem c1_wf_363 : checkGridWF 19 c1_g363 = true := rfl
theorem c1_r1_363 : rotGridNat 19 c1_g363 = c1_g363_r1 := rfl
theorem c1_wf_363_r1 : checkGridWF 19 c1_g363_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_363 : angSplitGridFast c1_g363_r1 = (c1_g361, c1_g362) := rfl

theorem c1_wf_379 : checkGridWF 19 c1_g379 = true := rfl
theorem c1_r1_379 : rotGridNat 19 c1_g379 = c1_g379_r1 := rfl
theorem c1_wf_379_r1 : checkGridWF 19 c1_g379_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_379 : angSplitGridFast c1_g379_r1 = (c1_g377, c1_g378) := rfl

theorem c1_wf_395 : checkGridWF 19 c1_g395 = true := rfl
def c1_t395 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_395 : checkBernTreeFast 19 BIAS1 c1_t395 c1_g395 = true := rfl
theorem c1_neg_395 : GridNeg 19 BIAS1 c1_g395 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t395 c1_g395 (checkGridWF_sound 19 c1_g395 c1_wf_395) c1_ok_395

theorem c1_wf_411 : checkGridWF 19 c1_g411 = true := rfl
def c1_t411 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_411 : checkBernTreeFast 19 BIAS1 c1_t411 c1_g411 = true := rfl
theorem c1_neg_411 : GridNeg 19 BIAS1 c1_g411 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t411 c1_g411 (checkGridWF_sound 19 c1_g411 c1_wf_411) c1_ok_411

theorem c1_wf_427 : checkGridWF 19 c1_g427 = true := rfl
def c1_t427 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_427 : checkBernTreeFast 19 BIAS1 c1_t427 c1_g427 = true := rfl
theorem c1_neg_427 : GridNeg 19 BIAS1 c1_g427 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t427 c1_g427 (checkGridWF_sound 19 c1_g427 c1_wf_427) c1_ok_427

end Tet
