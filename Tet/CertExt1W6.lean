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
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_5 : checkGridWF 19 c1_g5 = true := rfl
def c1_t5 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_5 : checkBernTreeFast 19 BIAS1 c1_t5 c1_g5 = true := rfl
theorem c1_neg_5 : GridNeg 19 BIAS1 c1_g5 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t5 c1_g5 (checkGridWF_sound 19 c1_g5 c1_wf_5) c1_ok_5

theorem c1_wf_21 : checkGridWF 19 c1_g21 = true := rfl
def c1_t21 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_21 : checkBernTreeFast 19 BIAS1 c1_t21 c1_g21 = true := rfl
theorem c1_neg_21 : GridNeg 19 BIAS1 c1_g21 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t21 c1_g21 (checkGridWF_sound 19 c1_g21 c1_wf_21) c1_ok_21

theorem c1_wf_37 : checkGridWF 19 c1_g37 = true := rfl
def c1_t37 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_37 : checkBernTreeFast 19 BIAS1 c1_t37 c1_g37 = true := rfl
theorem c1_neg_37 : GridNeg 19 BIAS1 c1_g37 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t37 c1_g37 (checkGridWF_sound 19 c1_g37 c1_wf_37) c1_ok_37

theorem c1_wf_53 : checkGridWF 19 c1_g53 = true := rfl
def c1_t53 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_53 : checkBernTreeFast 19 BIAS1 c1_t53 c1_g53 = true := rfl
theorem c1_neg_53 : GridNeg 19 BIAS1 c1_g53 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t53 c1_g53 (checkGridWF_sound 19 c1_g53 c1_wf_53) c1_ok_53

theorem c1_wf_69 : checkGridWF 19 c1_g69 = true := rfl
def c1_t69 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_69 : checkBernTreeFast 19 BIAS1 c1_t69 c1_g69 = true := rfl
theorem c1_neg_69 : GridNeg 19 BIAS1 c1_g69 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t69 c1_g69 (checkGridWF_sound 19 c1_g69 c1_wf_69) c1_ok_69

theorem c1_wf_85 : checkGridWF 19 c1_g85 = true := rfl
def c1_t85 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_85 : checkBernTreeFast 19 BIAS1 c1_t85 c1_g85 = true := rfl
theorem c1_neg_85 : GridNeg 19 BIAS1 c1_g85 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t85 c1_g85 (checkGridWF_sound 19 c1_g85 c1_wf_85) c1_ok_85

theorem c1_wf_101 : checkGridWF 19 c1_g101 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_101 : radSplitGridNat c1_g101 = (c1_g97, c1_g100) := rfl

theorem c1_wf_117 : checkGridWF 19 c1_g117 = true := rfl
def c1_t117 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_117 : checkBernTreeFast 19 BIAS1 c1_t117 c1_g117 = true := rfl
theorem c1_neg_117 : GridNeg 19 BIAS1 c1_g117 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t117 c1_g117 (checkGridWF_sound 19 c1_g117 c1_wf_117) c1_ok_117

theorem c1_wf_133 : checkGridWF 19 c1_g133 = true := rfl
def c1_t133 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_133 : checkBernTreeFast 19 BIAS1 c1_t133 c1_g133 = true := rfl
theorem c1_neg_133 : GridNeg 19 BIAS1 c1_g133 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t133 c1_g133 (checkGridWF_sound 19 c1_g133 c1_wf_133) c1_ok_133

theorem c1_wf_149 : checkGridWF 19 c1_g149 = true := rfl
def c1_t149 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_149 : checkBernTreeFast 19 BIAS1 c1_t149 c1_g149 = true := rfl
theorem c1_neg_149 : GridNeg 19 BIAS1 c1_g149 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t149 c1_g149 (checkGridWF_sound 19 c1_g149 c1_wf_149) c1_ok_149

theorem c1_wf_165 : checkGridWF 19 c1_g165 = true := rfl
def c1_t165 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_165 : checkBernTreeFast 19 BIAS1 c1_t165 c1_g165 = true := rfl
theorem c1_neg_165 : GridNeg 19 BIAS1 c1_g165 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t165 c1_g165 (checkGridWF_sound 19 c1_g165 c1_wf_165) c1_ok_165

theorem c1_wf_181 : checkGridWF 19 c1_g181 = true := rfl
def c1_t181 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_181 : checkBernTreeFast 19 BIAS1 c1_t181 c1_g181 = true := rfl
theorem c1_neg_181 : GridNeg 19 BIAS1 c1_g181 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t181 c1_g181 (checkGridWF_sound 19 c1_g181 c1_wf_181) c1_ok_181

theorem c1_wf_197 : checkGridWF 19 c1_g197 = true := rfl
theorem c1_r1_197 : rotGridNat 19 c1_g197 = c1_g197_r1 := rfl
theorem c1_r2_197 : rotGridNat 19 c1_g197_r1 = c1_g197_r2 := rfl
theorem c1_wf_197_r2 : checkGridWF 19 c1_g197_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_197 : angSplitGridFast c1_g197_r2 = (c1_g195, c1_g196) := rfl

theorem c1_wf_213 : checkGridWF 19 c1_g213 = true := rfl
def c1_t213 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_213 : checkBernTreeFast 19 BIAS1 c1_t213 c1_g213 = true := rfl
theorem c1_neg_213 : GridNeg 19 BIAS1 c1_g213 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t213 c1_g213 (checkGridWF_sound 19 c1_g213 c1_wf_213) c1_ok_213

theorem c1_wf_229 : checkGridWF 19 c1_g229 = true := rfl
def c1_t229 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_229 : checkBernTreeFast 19 BIAS1 c1_t229 c1_g229 = true := rfl
theorem c1_neg_229 : GridNeg 19 BIAS1 c1_g229 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t229 c1_g229 (checkGridWF_sound 19 c1_g229 c1_wf_229) c1_ok_229

theorem c1_wf_245 : checkGridWF 19 c1_g245 = true := rfl
theorem c1_r1_245 : rotGridNat 19 c1_g245 = c1_g245_r1 := rfl
theorem c1_wf_245_r1 : checkGridWF 19 c1_g245_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_245 : angSplitGridFast c1_g245_r1 = (c1_g243, c1_g244) := rfl

theorem c1_wf_261 : checkGridWF 19 c1_g261 = true := rfl
def c1_t261 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_261 : checkBernTreeFast 19 BIAS1 c1_t261 c1_g261 = true := rfl
theorem c1_neg_261 : GridNeg 19 BIAS1 c1_g261 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t261 c1_g261 (checkGridWF_sound 19 c1_g261 c1_wf_261) c1_ok_261

theorem c1_wf_277 : checkGridWF 19 c1_g277 = true := rfl
def c1_t277 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_277 : checkBernTreeFast 19 BIAS1 c1_t277 c1_g277 = true := rfl
theorem c1_neg_277 : GridNeg 19 BIAS1 c1_g277 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t277 c1_g277 (checkGridWF_sound 19 c1_g277 c1_wf_277) c1_ok_277

theorem c1_wf_293 : checkGridWF 19 c1_g293 = true := rfl
theorem c1_r1_293 : rotGridNat 19 c1_g293 = c1_g293_r1 := rfl
theorem c1_r2_293 : rotGridNat 19 c1_g293_r1 = c1_g293_r2 := rfl
theorem c1_wf_293_r2 : checkGridWF 19 c1_g293_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_293 : angSplitGridFast c1_g293_r2 = (c1_g291, c1_g292) := rfl

theorem c1_wf_309 : checkGridWF 19 c1_g309 = true := rfl
def c1_t309 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_309 : checkBernTreeFast 19 BIAS1 c1_t309 c1_g309 = true := rfl
theorem c1_neg_309 : GridNeg 19 BIAS1 c1_g309 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t309 c1_g309 (checkGridWF_sound 19 c1_g309 c1_wf_309) c1_ok_309

theorem c1_wf_325 : checkGridWF 19 c1_g325 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_325 : radSplitGridNat c1_g325 = (c1_g323, c1_g324) := rfl

theorem c1_wf_341 : checkGridWF 19 c1_g341 = true := rfl
theorem c1_r1_341 : rotGridNat 19 c1_g341 = c1_g341_r1 := rfl
theorem c1_wf_341_r1 : checkGridWF 19 c1_g341_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_341 : angSplitGridFast c1_g341_r1 = (c1_g335, c1_g340) := rfl

theorem c1_wf_357 : checkGridWF 19 c1_g357 = true := rfl
def c1_t357 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_357 : checkBernTreeFast 19 BIAS1 c1_t357 c1_g357 = true := rfl
theorem c1_neg_357 : GridNeg 19 BIAS1 c1_g357 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t357 c1_g357 (checkGridWF_sound 19 c1_g357 c1_wf_357) c1_ok_357

theorem c1_wf_373 : checkGridWF 19 c1_g373 = true := rfl
def c1_t373 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_373 : checkBernTreeFast 19 BIAS1 c1_t373 c1_g373 = true := rfl
theorem c1_neg_373 : GridNeg 19 BIAS1 c1_g373 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t373 c1_g373 (checkGridWF_sound 19 c1_g373 c1_wf_373) c1_ok_373

theorem c1_wf_389 : checkGridWF 19 c1_g389 = true := rfl
def c1_t389 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_389 : checkBernTreeFast 19 BIAS1 c1_t389 c1_g389 = true := rfl
theorem c1_neg_389 : GridNeg 19 BIAS1 c1_g389 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t389 c1_g389 (checkGridWF_sound 19 c1_g389 c1_wf_389) c1_ok_389

theorem c1_wf_405 : checkGridWF 19 c1_g405 = true := rfl
theorem c1_r1_405 : rotGridNat 19 c1_g405 = c1_g405_r1 := rfl
theorem c1_r2_405 : rotGridNat 19 c1_g405_r1 = c1_g405_r2 := rfl
theorem c1_wf_405_r2 : checkGridWF 19 c1_g405_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_405 : angSplitGridFast c1_g405_r2 = (c1_g393, c1_g404) := rfl

theorem c1_wf_421 : checkGridWF 19 c1_g421 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_421 : angSplitGridFast c1_g421 = (c1_g419, c1_g420) := rfl

theorem c1_wf_437 : checkGridWF 19 c1_g437 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_437 : angSplitGridFast c1_g437 = (c1_g329, c1_g436) := rfl

end Tet
