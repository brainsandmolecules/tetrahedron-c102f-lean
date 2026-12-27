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
public import Tet.CertExt1Grids10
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
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_9 : checkGridWF 19 c1_g9 = true := rfl
def c1_t9 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_9 : checkBernTreeFast 19 BIAS1 c1_t9 c1_g9 = true := rfl
theorem c1_neg_9 : GridNeg 19 BIAS1 c1_g9 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t9 c1_g9 (checkGridWF_sound 19 c1_g9 c1_wf_9) c1_ok_9

theorem c1_wf_25 : checkGridWF 19 c1_g25 = true := rfl
def c1_t25 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_25 : checkBernTreeFast 19 BIAS1 c1_t25 c1_g25 = true := rfl
theorem c1_neg_25 : GridNeg 19 BIAS1 c1_g25 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t25 c1_g25 (checkGridWF_sound 19 c1_g25 c1_wf_25) c1_ok_25

theorem c1_wf_41 : checkGridWF 19 c1_g41 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_41 : radSplitGridNat c1_g41 = (c1_g37, c1_g40) := rfl

theorem c1_wf_57 : checkGridWF 19 c1_g57 = true := rfl
theorem c1_r1_57 : rotGridNat 19 c1_g57 = c1_g57_r1 := rfl
theorem c1_wf_57_r1 : checkGridWF 19 c1_g57_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_57 : angSplitGridFast c1_g57_r1 = (c1_g55, c1_g56) := rfl

theorem c1_wf_73 : checkGridWF 19 c1_g73 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_73 : angSplitGridFast c1_g73 = (c1_g71, c1_g72) := rfl

theorem c1_wf_89 : checkGridWF 19 c1_g89 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_89 : angSplitGridFast c1_g89 = (c1_g87, c1_g88) := rfl

theorem c1_wf_105 : checkGridWF 19 c1_g105 = true := rfl
theorem c1_r1_105 : rotGridNat 19 c1_g105 = c1_g105_r1 := rfl
theorem c1_r2_105 : rotGridNat 19 c1_g105_r1 = c1_g105_r2 := rfl
theorem c1_wf_105_r2 : checkGridWF 19 c1_g105_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_105 : angSplitGridFast c1_g105_r2 = (c1_g67, c1_g104) := rfl

theorem c1_wf_121 : checkGridWF 19 c1_g121 = true := rfl
theorem c1_r1_121 : rotGridNat 19 c1_g121 = c1_g121_r1 := rfl
theorem c1_r2_121 : rotGridNat 19 c1_g121_r1 = c1_g121_r2 := rfl
theorem c1_wf_121_r2 : checkGridWF 19 c1_g121_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_121 : angSplitGridFast c1_g121_r2 = (c1_g109, c1_g120) := rfl

theorem c1_wf_137 : checkGridWF 19 c1_g137 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_137 : radSplitGridNat c1_g137 = (c1_g135, c1_g136) := rfl

theorem c1_wf_153 : checkGridWF 19 c1_g153 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_153 : radSplitGridNat c1_g153 = (c1_g151, c1_g152) := rfl

theorem c1_wf_169 : checkGridWF 19 c1_g169 = true := rfl
theorem c1_r1_169 : rotGridNat 19 c1_g169 = c1_g169_r1 := rfl
theorem c1_r2_169 : rotGridNat 19 c1_g169_r1 = c1_g169_r2 := rfl
theorem c1_wf_169_r2 : checkGridWF 19 c1_g169_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_169 : angSplitGridFast c1_g169_r2 = (c1_g167, c1_g168) := rfl

theorem c1_wf_185 : checkGridWF 19 c1_g185 = true := rfl
theorem c1_r1_185 : rotGridNat 19 c1_g185 = c1_g185_r1 := rfl
theorem c1_wf_185_r1 : checkGridWF 19 c1_g185_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_185 : angSplitGridFast c1_g185_r1 = (c1_g181, c1_g184) := rfl

theorem c1_wf_201 : checkGridWF 19 c1_g201 = true := rfl
theorem c1_r1_201 : rotGridNat 19 c1_g201 = c1_g201_r1 := rfl
theorem c1_r2_201 : rotGridNat 19 c1_g201_r1 = c1_g201_r2 := rfl
theorem c1_wf_201_r2 : checkGridWF 19 c1_g201_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_201 : angSplitGridFast c1_g201_r2 = (c1_g199, c1_g200) := rfl

theorem c1_wf_217 : checkGridWF 19 c1_g217 = true := rfl
theorem c1_r1_217 : rotGridNat 19 c1_g217 = c1_g217_r1 := rfl
theorem c1_wf_217_r1 : checkGridWF 19 c1_g217_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_217 : angSplitGridFast c1_g217_r1 = (c1_g213, c1_g216) := rfl

theorem c1_wf_233 : checkGridWF 19 c1_g233 = true := rfl
def c1_t233 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_233 : checkBernTreeFast 19 BIAS1 c1_t233 c1_g233 = true := rfl
theorem c1_neg_233 : GridNeg 19 BIAS1 c1_g233 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t233 c1_g233 (checkGridWF_sound 19 c1_g233 c1_wf_233) c1_ok_233

theorem c1_wf_249 : checkGridWF 19 c1_g249 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_249 : radSplitGridNat c1_g249 = (c1_g245, c1_g248) := rfl

theorem c1_wf_265 : checkGridWF 19 c1_g265 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_265 : radSplitGridNat c1_g265 = (c1_g263, c1_g264) := rfl

theorem c1_wf_281 : checkGridWF 19 c1_g281 = true := rfl
def c1_t281 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_281 : checkBernTreeFast 19 BIAS1 c1_t281 c1_g281 = true := rfl
theorem c1_neg_281 : GridNeg 19 BIAS1 c1_g281 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t281 c1_g281 (checkGridWF_sound 19 c1_g281 c1_wf_281) c1_ok_281

theorem c1_wf_297 : checkGridWF 19 c1_g297 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_297 : radSplitGridNat c1_g297 = (c1_g295, c1_g296) := rfl

theorem c1_wf_313 : checkGridWF 19 c1_g313 = true := rfl
def c1_t313 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_313 : checkBernTreeFast 19 BIAS1 c1_t313 c1_g313 = true := rfl
theorem c1_neg_313 : GridNeg 19 BIAS1 c1_g313 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t313 c1_g313 (checkGridWF_sound 19 c1_g313 c1_wf_313) c1_ok_313

theorem c1_wf_329 : checkGridWF 19 c1_g329 = true := rfl
theorem c1_r1_329 : rotGridNat 19 c1_g329 = c1_g329_r1 := rfl
theorem c1_wf_329_r1 : checkGridWF 19 c1_g329_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_329 : angSplitGridFast c1_g329_r1 = (c1_g327, c1_g328) := rfl

theorem c1_wf_345 : checkGridWF 19 c1_g345 = true := rfl
def c1_t345 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_345 : checkBernTreeFast 19 BIAS1 c1_t345 c1_g345 = true := rfl
theorem c1_neg_345 : GridNeg 19 BIAS1 c1_g345 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t345 c1_g345 (checkGridWF_sound 19 c1_g345 c1_wf_345) c1_ok_345

theorem c1_wf_361 : checkGridWF 19 c1_g361 = true := rfl
theorem c1_r1_361 : rotGridNat 19 c1_g361 = c1_g361_r1 := rfl
theorem c1_r2_361 : rotGridNat 19 c1_g361_r1 = c1_g361_r2 := rfl
theorem c1_wf_361_r2 : checkGridWF 19 c1_g361_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_361 : angSplitGridFast c1_g361_r2 = (c1_g353, c1_g360) := rfl

theorem c1_wf_377 : checkGridWF 19 c1_g377 = true := rfl
def c1_t377 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_377 : checkBernTreeFast 19 BIAS1 c1_t377 c1_g377 = true := rfl
theorem c1_neg_377 : GridNeg 19 BIAS1 c1_g377 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t377 c1_g377 (checkGridWF_sound 19 c1_g377 c1_wf_377) c1_ok_377

theorem c1_wf_393 : checkGridWF 19 c1_g393 = true := rfl
def c1_t393 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_393 : checkBernTreeFast 19 BIAS1 c1_t393 c1_g393 = true := rfl
theorem c1_neg_393 : GridNeg 19 BIAS1 c1_g393 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t393 c1_g393 (checkGridWF_sound 19 c1_g393 c1_wf_393) c1_ok_393

theorem c1_wf_409 : checkGridWF 19 c1_g409 = true := rfl
theorem c1_r1_409 : rotGridNat 19 c1_g409 = c1_g409_r1 := rfl
theorem c1_wf_409_r1 : checkGridWF 19 c1_g409_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_409 : angSplitGridFast c1_g409_r1 = (c1_g407, c1_g408) := rfl

theorem c1_wf_425 : checkGridWF 19 c1_g425 = true := rfl
theorem c1_r1_425 : rotGridNat 19 c1_g425 = c1_g425_r1 := rfl
theorem c1_r2_425 : rotGridNat 19 c1_g425_r1 = c1_g425_r2 := rfl
theorem c1_wf_425_r2 : checkGridWF 19 c1_g425_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_425 : angSplitGridFast c1_g425_r2 = (c1_g415, c1_g424) := rfl

end Tet
