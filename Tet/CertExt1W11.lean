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

theorem c1_wf_10 : checkGridWF 19 c1_g10 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_10 : angSplitGridFast c1_g10 = (c1_g8, c1_g9) := rfl

theorem c1_wf_26 : checkGridWF 19 c1_g26 = true := rfl
def c1_t26 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_26 : checkBernTreeFast 19 BIAS1 c1_t26 c1_g26 = true := rfl
theorem c1_neg_26 : GridNeg 19 BIAS1 c1_g26 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t26 c1_g26 (checkGridWF_sound 19 c1_g26 c1_wf_26) c1_ok_26

theorem c1_wf_42 : checkGridWF 19 c1_g42 = true := rfl
def c1_t42 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_42 : checkBernTreeFast 19 BIAS1 c1_t42 c1_g42 = true := rfl
theorem c1_neg_42 : GridNeg 19 BIAS1 c1_g42 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t42 c1_g42 (checkGridWF_sound 19 c1_g42 c1_wf_42) c1_ok_42

theorem c1_wf_58 : checkGridWF 19 c1_g58 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_58 : angSplitGridFast c1_g58 = (c1_g52, c1_g57) := rfl

theorem c1_wf_74 : checkGridWF 19 c1_g74 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_74 : radSplitGridNat c1_g74 = (c1_g70, c1_g73) := rfl

theorem c1_wf_90 : checkGridWF 19 c1_g90 = true := rfl
def c1_t90 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_90 : checkBernTreeFast 19 BIAS1 c1_t90 c1_g90 = true := rfl
theorem c1_neg_90 : GridNeg 19 BIAS1 c1_g90 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t90 c1_g90 (checkGridWF_sound 19 c1_g90 c1_wf_90) c1_ok_90

theorem c1_wf_106 : checkGridWF 19 c1_g106 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_106 : radSplitGridNat c1_g106 = (c1_g20, c1_g105) := rfl

theorem c1_wf_122 : checkGridWF 19 c1_g122 = true := rfl
def c1_t122 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_122 : checkBernTreeFast 19 BIAS1 c1_t122 c1_g122 = true := rfl
theorem c1_neg_122 : GridNeg 19 BIAS1 c1_g122 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t122 c1_g122 (checkGridWF_sound 19 c1_g122 c1_wf_122) c1_ok_122

theorem c1_wf_138 : checkGridWF 19 c1_g138 = true := rfl
theorem c1_r1_138 : rotGridNat 19 c1_g138 = c1_g138_r1 := rfl
theorem c1_r2_138 : rotGridNat 19 c1_g138_r1 = c1_g138_r2 := rfl
theorem c1_wf_138_r2 : checkGridWF 19 c1_g138_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_138 : angSplitGridFast c1_g138_r2 = (c1_g130, c1_g137) := rfl

theorem c1_wf_154 : checkGridWF 19 c1_g154 = true := rfl
theorem c1_r1_154 : rotGridNat 19 c1_g154 = c1_g154_r1 := rfl
theorem c1_r2_154 : rotGridNat 19 c1_g154_r1 = c1_g154_r2 := rfl
theorem c1_wf_154_r2 : checkGridWF 19 c1_g154_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_154 : angSplitGridFast c1_g154_r2 = (c1_g150, c1_g153) := rfl

theorem c1_wf_170 : checkGridWF 19 c1_g170 = true := rfl
def c1_t170 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_170 : checkBernTreeFast 19 BIAS1 c1_t170 c1_g170 = true := rfl
theorem c1_neg_170 : GridNeg 19 BIAS1 c1_g170 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t170 c1_g170 (checkGridWF_sound 19 c1_g170 c1_wf_170) c1_ok_170

theorem c1_wf_186 : checkGridWF 19 c1_g186 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_186 : angSplitGridFast c1_g186 = (c1_g180, c1_g185) := rfl

theorem c1_wf_202 : checkGridWF 19 c1_g202 = true := rfl
def c1_t202 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_202 : checkBernTreeFast 19 BIAS1 c1_t202 c1_g202 = true := rfl
theorem c1_neg_202 : GridNeg 19 BIAS1 c1_g202 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t202 c1_g202 (checkGridWF_sound 19 c1_g202 c1_wf_202) c1_ok_202

theorem c1_wf_218 : checkGridWF 19 c1_g218 = true := rfl
def c1_t218 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_218 : checkBernTreeFast 19 BIAS1 c1_t218 c1_g218 = true := rfl
theorem c1_neg_218 : GridNeg 19 BIAS1 c1_g218 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t218 c1_g218 (checkGridWF_sound 19 c1_g218 c1_wf_218) c1_ok_218

theorem c1_wf_234 : checkGridWF 19 c1_g234 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_234 : radSplitGridNat c1_g234 = (c1_g232, c1_g233) := rfl

theorem c1_wf_250 : checkGridWF 19 c1_g250 = true := rfl
theorem c1_r1_250 : rotGridNat 19 c1_g250 = c1_g250_r1 := rfl
theorem c1_r2_250 : rotGridNat 19 c1_g250_r1 = c1_g250_r2 := rfl
theorem c1_wf_250_r2 : checkGridWF 19 c1_g250_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_250 : angSplitGridFast c1_g250_r2 = (c1_g242, c1_g249) := rfl

theorem c1_wf_266 : checkGridWF 19 c1_g266 = true := rfl
theorem c1_r1_266 : rotGridNat 19 c1_g266 = c1_g266_r1 := rfl
theorem c1_wf_266_r1 : checkGridWF 19 c1_g266_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_266 : angSplitGridFast c1_g266_r1 = (c1_g260, c1_g265) := rfl

theorem c1_wf_282 : checkGridWF 19 c1_g282 = true := rfl
def c1_t282 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_282 : checkBernTreeFast 19 BIAS1 c1_t282 c1_g282 = true := rfl
theorem c1_neg_282 : GridNeg 19 BIAS1 c1_g282 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t282 c1_g282 (checkGridWF_sound 19 c1_g282 c1_wf_282) c1_ok_282

theorem c1_wf_298 : checkGridWF 19 c1_g298 = true := rfl
def c1_t298 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_298 : checkBernTreeFast 19 BIAS1 c1_t298 c1_g298 = true := rfl
theorem c1_neg_298 : GridNeg 19 BIAS1 c1_g298 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t298 c1_g298 (checkGridWF_sound 19 c1_g298 c1_wf_298) c1_ok_298

theorem c1_wf_314 : checkGridWF 19 c1_g314 = true := rfl
theorem c1_r1_314 : rotGridNat 19 c1_g314 = c1_g314_r1 := rfl
theorem c1_wf_314_r1 : checkGridWF 19 c1_g314_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_314 : angSplitGridFast c1_g314_r1 = (c1_g312, c1_g313) := rfl

theorem c1_wf_330 : checkGridWF 19 c1_g330 = true := rfl
def c1_t330 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_330 : checkBernTreeFast 19 BIAS1 c1_t330 c1_g330 = true := rfl
theorem c1_neg_330 : GridNeg 19 BIAS1 c1_g330 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t330 c1_g330 (checkGridWF_sound 19 c1_g330 c1_wf_330) c1_ok_330

theorem c1_wf_346 : checkGridWF 19 c1_g346 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_346 : radSplitGridNat c1_g346 = (c1_g344, c1_g345) := rfl

theorem c1_wf_362 : checkGridWF 19 c1_g362 = true := rfl
def c1_t362 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_362 : checkBernTreeFast 19 BIAS1 c1_t362 c1_g362 = true := rfl
theorem c1_neg_362 : GridNeg 19 BIAS1 c1_g362 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t362 c1_g362 (checkGridWF_sound 19 c1_g362 c1_wf_362) c1_ok_362

theorem c1_wf_378 : checkGridWF 19 c1_g378 = true := rfl
def c1_t378 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_378 : checkBernTreeFast 19 BIAS1 c1_t378 c1_g378 = true := rfl
theorem c1_neg_378 : GridNeg 19 BIAS1 c1_g378 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t378 c1_g378 (checkGridWF_sound 19 c1_g378 c1_wf_378) c1_ok_378

theorem c1_wf_394 : checkGridWF 19 c1_g394 = true := rfl
def c1_t394 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_394 : checkBernTreeFast 19 BIAS1 c1_t394 c1_g394 = true := rfl
theorem c1_neg_394 : GridNeg 19 BIAS1 c1_g394 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t394 c1_g394 (checkGridWF_sound 19 c1_g394 c1_wf_394) c1_ok_394

theorem c1_wf_410 : checkGridWF 19 c1_g410 = true := rfl
theorem c1_r1_410 : rotGridNat 19 c1_g410 = c1_g410_r1 := rfl
theorem c1_r2_410 : rotGridNat 19 c1_g410_r1 = c1_g410_r2 := rfl
theorem c1_wf_410_r2 : checkGridWF 19 c1_g410_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_410 : angSplitGridFast c1_g410_r2 = (c1_g384, c1_g409) := rfl

theorem c1_wf_426 : checkGridWF 19 c1_g426 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_426 : radSplitGridNat c1_g426 = (c1_g414, c1_g425) := rfl

end Tet
