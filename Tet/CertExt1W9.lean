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
public import Tet.CertExt1Grids10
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
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_8 : checkGridWF 19 c1_g8 = true := rfl
def c1_t8 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_8 : checkBernTreeFast 19 BIAS1 c1_t8 c1_g8 = true := rfl
theorem c1_neg_8 : GridNeg 19 BIAS1 c1_g8 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t8 c1_g8 (checkGridWF_sound 19 c1_g8 c1_wf_8) c1_ok_8

theorem c1_wf_24 : checkGridWF 19 c1_g24 = true := rfl
def c1_t24 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_24 : checkBernTreeFast 19 BIAS1 c1_t24 c1_g24 = true := rfl
theorem c1_neg_24 : GridNeg 19 BIAS1 c1_g24 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t24 c1_g24 (checkGridWF_sound 19 c1_g24 c1_wf_24) c1_ok_24

theorem c1_wf_40 : checkGridWF 19 c1_g40 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_40 : angSplitGridFast c1_g40 = (c1_g38, c1_g39) := rfl

theorem c1_wf_56 : checkGridWF 19 c1_g56 = true := rfl
def c1_t56 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_56 : checkBernTreeFast 19 BIAS1 c1_t56 c1_g56 = true := rfl
theorem c1_neg_56 : GridNeg 19 BIAS1 c1_g56 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t56 c1_g56 (checkGridWF_sound 19 c1_g56 c1_wf_56) c1_ok_56

theorem c1_wf_72 : checkGridWF 19 c1_g72 = true := rfl
def c1_t72 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_72 : checkBernTreeFast 19 BIAS1 c1_t72 c1_g72 = true := rfl
theorem c1_neg_72 : GridNeg 19 BIAS1 c1_g72 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t72 c1_g72 (checkGridWF_sound 19 c1_g72 c1_wf_72) c1_ok_72

theorem c1_wf_88 : checkGridWF 19 c1_g88 = true := rfl
def c1_t88 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_88 : checkBernTreeFast 19 BIAS1 c1_t88 c1_g88 = true := rfl
theorem c1_neg_88 : GridNeg 19 BIAS1 c1_g88 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t88 c1_g88 (checkGridWF_sound 19 c1_g88 c1_wf_88) c1_ok_88

theorem c1_wf_104 : checkGridWF 19 c1_g104 = true := rfl
theorem c1_r1_104 : rotGridNat 19 c1_g104 = c1_g104_r1 := rfl
theorem c1_wf_104_r1 : checkGridWF 19 c1_g104_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_104 : angSplitGridFast c1_g104_r1 = (c1_g78, c1_g103) := rfl

theorem c1_wf_120 : checkGridWF 19 c1_g120 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_120 : radSplitGridNat c1_g120 = (c1_g116, c1_g119) := rfl

theorem c1_wf_136 : checkGridWF 19 c1_g136 = true := rfl
def c1_t136 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_136 : checkBernTreeFast 19 BIAS1 c1_t136 c1_g136 = true := rfl
theorem c1_neg_136 : GridNeg 19 BIAS1 c1_g136 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t136 c1_g136 (checkGridWF_sound 19 c1_g136 c1_wf_136) c1_ok_136

theorem c1_wf_152 : checkGridWF 19 c1_g152 = true := rfl
def c1_t152 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_152 : checkBernTreeFast 19 BIAS1 c1_t152 c1_g152 = true := rfl
theorem c1_neg_152 : GridNeg 19 BIAS1 c1_g152 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t152 c1_g152 (checkGridWF_sound 19 c1_g152 c1_wf_152) c1_ok_152

theorem c1_wf_168 : checkGridWF 19 c1_g168 = true := rfl
def c1_t168 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_168 : checkBernTreeFast 19 BIAS1 c1_t168 c1_g168 = true := rfl
theorem c1_neg_168 : GridNeg 19 BIAS1 c1_g168 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t168 c1_g168 (checkGridWF_sound 19 c1_g168 c1_wf_168) c1_ok_168

theorem c1_wf_184 : checkGridWF 19 c1_g184 = true := rfl
theorem c1_r1_184 : rotGridNat 19 c1_g184 = c1_g184_r1 := rfl
theorem c1_wf_184_r1 : checkGridWF 19 c1_g184_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_184 : angSplitGridFast c1_g184_r1 = (c1_g182, c1_g183) := rfl

theorem c1_wf_200 : checkGridWF 19 c1_g200 = true := rfl
def c1_t200 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_200 : checkBernTreeFast 19 BIAS1 c1_t200 c1_g200 = true := rfl
theorem c1_neg_200 : GridNeg 19 BIAS1 c1_g200 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t200 c1_g200 (checkGridWF_sound 19 c1_g200 c1_wf_200) c1_ok_200

theorem c1_wf_216 : checkGridWF 19 c1_g216 = true := rfl
theorem c1_r1_216 : rotGridNat 19 c1_g216 = c1_g216_r1 := rfl
theorem c1_wf_216_r1 : checkGridWF 19 c1_g216_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_216 : angSplitGridFast c1_g216_r1 = (c1_g214, c1_g215) := rfl

theorem c1_wf_232 : checkGridWF 19 c1_g232 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_232 : angSplitGridFast c1_g232 = (c1_g228, c1_g231) := rfl

theorem c1_wf_248 : checkGridWF 19 c1_g248 = true := rfl
theorem c1_r1_248 : rotGridNat 19 c1_g248 = c1_g248_r1 := rfl
theorem c1_wf_248_r1 : checkGridWF 19 c1_g248_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_248 : angSplitGridFast c1_g248_r1 = (c1_g246, c1_g247) := rfl

theorem c1_wf_264 : checkGridWF 19 c1_g264 = true := rfl
def c1_t264 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_264 : checkBernTreeFast 19 BIAS1 c1_t264 c1_g264 = true := rfl
theorem c1_neg_264 : GridNeg 19 BIAS1 c1_g264 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t264 c1_g264 (checkGridWF_sound 19 c1_g264 c1_wf_264) c1_ok_264

theorem c1_wf_280 : checkGridWF 19 c1_g280 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_280 : radSplitGridNat c1_g280 = (c1_g274, c1_g279) := rfl

theorem c1_wf_296 : checkGridWF 19 c1_g296 = true := rfl
def c1_t296 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_296 : checkBernTreeFast 19 BIAS1 c1_t296 c1_g296 = true := rfl
theorem c1_neg_296 : GridNeg 19 BIAS1 c1_g296 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t296 c1_g296 (checkGridWF_sound 19 c1_g296 c1_wf_296) c1_ok_296

theorem c1_wf_312 : checkGridWF 19 c1_g312 = true := rfl
theorem c1_r1_312 : rotGridNat 19 c1_g312 = c1_g312_r1 := rfl
theorem c1_wf_312_r1 : checkGridWF 19 c1_g312_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_312 : angSplitGridFast c1_g312_r1 = (c1_g310, c1_g311) := rfl

theorem c1_wf_328 : checkGridWF 19 c1_g328 = true := rfl
def c1_t328 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_328 : checkBernTreeFast 19 BIAS1 c1_t328 c1_g328 = true := rfl
theorem c1_neg_328 : GridNeg 19 BIAS1 c1_g328 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t328 c1_g328 (checkGridWF_sound 19 c1_g328 c1_wf_328) c1_ok_328

theorem c1_wf_344 : checkGridWF 19 c1_g344 = true := rfl
def c1_t344 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_344 : checkBernTreeFast 19 BIAS1 c1_t344 c1_g344 = true := rfl
theorem c1_neg_344 : GridNeg 19 BIAS1 c1_g344 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t344 c1_g344 (checkGridWF_sound 19 c1_g344 c1_wf_344) c1_ok_344

theorem c1_wf_360 : checkGridWF 19 c1_g360 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_360 : radSplitGridNat c1_g360 = (c1_g354, c1_g359) := rfl

theorem c1_wf_376 : checkGridWF 19 c1_g376 = true := rfl
def c1_t376 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_376 : checkBernTreeFast 19 BIAS1 c1_t376 c1_g376 = true := rfl
theorem c1_neg_376 : GridNeg 19 BIAS1 c1_g376 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t376 c1_g376 (checkGridWF_sound 19 c1_g376 c1_wf_376) c1_ok_376

theorem c1_wf_392 : checkGridWF 19 c1_g392 = true := rfl
def c1_t392 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_392 : checkBernTreeFast 19 BIAS1 c1_t392 c1_g392 = true := rfl
theorem c1_neg_392 : GridNeg 19 BIAS1 c1_g392 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t392 c1_g392 (checkGridWF_sound 19 c1_g392 c1_wf_392) c1_ok_392

theorem c1_wf_408 : checkGridWF 19 c1_g408 = true := rfl
def c1_t408 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_408 : checkBernTreeFast 19 BIAS1 c1_t408 c1_g408 = true := rfl
theorem c1_neg_408 : GridNeg 19 BIAS1 c1_g408 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t408 c1_g408 (checkGridWF_sound 19 c1_g408 c1_wf_408) c1_ok_408

theorem c1_wf_424 : checkGridWF 19 c1_g424 = true := rfl
theorem c1_r1_424 : rotGridNat 19 c1_g424 = c1_g424_r1 := rfl
theorem c1_wf_424_r1 : checkGridWF 19 c1_g424_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_424 : angSplitGridFast c1_g424_r1 = (c1_g422, c1_g423) := rfl

theorem c1_wf_440 : checkGridWF 19 c1_g440 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_440 : radSplitGridNat c1_g440 = (c1_g106, c1_g439) := rfl

end Tet
