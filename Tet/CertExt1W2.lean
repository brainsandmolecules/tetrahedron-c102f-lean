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
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_1 : checkGridWF 19 c1_g1 = true := rfl
def c1_t1 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_1 : checkBernTreeFast 19 BIAS1 c1_t1 c1_g1 = true := rfl
theorem c1_neg_1 : GridNeg 19 BIAS1 c1_g1 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t1 c1_g1 (checkGridWF_sound 19 c1_g1 c1_wf_1) c1_ok_1

theorem c1_wf_17 : checkGridWF 19 c1_g17 = true := rfl
def c1_t17 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_17 : checkBernTreeFast 19 BIAS1 c1_t17 c1_g17 = true := rfl
theorem c1_neg_17 : GridNeg 19 BIAS1 c1_g17 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t17 c1_g17 (checkGridWF_sound 19 c1_g17 c1_wf_17) c1_ok_17

theorem c1_wf_33 : checkGridWF 19 c1_g33 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_33 : radSplitGridNat c1_g33 = (c1_g23, c1_g32) := rfl

theorem c1_wf_49 : checkGridWF 19 c1_g49 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_49 : radSplitGridNat c1_g49 = (c1_g45, c1_g48) := rfl

theorem c1_wf_65 : checkGridWF 19 c1_g65 = true := rfl
theorem c1_r1_65 : rotGridNat 19 c1_g65 = c1_g65_r1 := rfl
theorem c1_wf_65_r1 : checkGridWF 19 c1_g65_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_65 : angSplitGridFast c1_g65_r1 = (c1_g43, c1_g64) := rfl

theorem c1_wf_81 : checkGridWF 19 c1_g81 = true := rfl
def c1_t81 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_81 : checkBernTreeFast 19 BIAS1 c1_t81 c1_g81 = true := rfl
theorem c1_neg_81 : GridNeg 19 BIAS1 c1_g81 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t81 c1_g81 (checkGridWF_sound 19 c1_g81 c1_wf_81) c1_ok_81

theorem c1_wf_97 : checkGridWF 19 c1_g97 = true := rfl
def c1_t97 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_97 : checkBernTreeFast 19 BIAS1 c1_t97 c1_g97 = true := rfl
theorem c1_neg_97 : GridNeg 19 BIAS1 c1_g97 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t97 c1_g97 (checkGridWF_sound 19 c1_g97 c1_wf_97) c1_ok_97

theorem c1_wf_113 : checkGridWF 19 c1_g113 = true := rfl
def c1_t113 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_113 : checkBernTreeFast 19 BIAS1 c1_t113 c1_g113 = true := rfl
theorem c1_neg_113 : GridNeg 19 BIAS1 c1_g113 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t113 c1_g113 (checkGridWF_sound 19 c1_g113 c1_wf_113) c1_ok_113

theorem c1_wf_129 : checkGridWF 19 c1_g129 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_129 : angSplitGridFast c1_g129 = (c1_g127, c1_g128) := rfl

theorem c1_wf_145 : checkGridWF 19 c1_g145 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_145 : radSplitGridNat c1_g145 = (c1_g143, c1_g144) := rfl

theorem c1_wf_161 : checkGridWF 19 c1_g161 = true := rfl
def c1_t161 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_161 : checkBernTreeFast 19 BIAS1 c1_t161 c1_g161 = true := rfl
theorem c1_neg_161 : GridNeg 19 BIAS1 c1_g161 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t161 c1_g161 (checkGridWF_sound 19 c1_g161 c1_wf_161) c1_ok_161

theorem c1_wf_177 : checkGridWF 19 c1_g177 = true := rfl
def c1_t177 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_177 : checkBernTreeFast 19 BIAS1 c1_t177 c1_g177 = true := rfl
theorem c1_neg_177 : GridNeg 19 BIAS1 c1_g177 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t177 c1_g177 (checkGridWF_sound 19 c1_g177 c1_wf_177) c1_ok_177

theorem c1_wf_193 : checkGridWF 19 c1_g193 = true := rfl
theorem c1_r1_193 : rotGridNat 19 c1_g193 = c1_g193_r1 := rfl
theorem c1_r2_193 : rotGridNat 19 c1_g193_r1 = c1_g193_r2 := rfl
theorem c1_wf_193_r2 : checkGridWF 19 c1_g193_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_193 : angSplitGridFast c1_g193_r2 = (c1_g191, c1_g192) := rfl

theorem c1_wf_209 : checkGridWF 19 c1_g209 = true := rfl
def c1_t209 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_209 : checkBernTreeFast 19 BIAS1 c1_t209 c1_g209 = true := rfl
theorem c1_neg_209 : GridNeg 19 BIAS1 c1_g209 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t209 c1_g209 (checkGridWF_sound 19 c1_g209 c1_wf_209) c1_ok_209

theorem c1_wf_225 : checkGridWF 19 c1_g225 = true := rfl
theorem c1_r1_225 : rotGridNat 19 c1_g225 = c1_g225_r1 := rfl
theorem c1_wf_225_r1 : checkGridWF 19 c1_g225_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_225 : angSplitGridFast c1_g225_r1 = (c1_g217, c1_g224) := rfl

theorem c1_wf_241 : checkGridWF 19 c1_g241 = true := rfl
theorem c1_r1_241 : rotGridNat 19 c1_g241 = c1_g241_r1 := rfl
theorem c1_r2_241 : rotGridNat 19 c1_g241_r1 = c1_g241_r2 := rfl
theorem c1_wf_241_r2 : checkGridWF 19 c1_g241_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_241 : angSplitGridFast c1_g241_r2 = (c1_g239, c1_g240) := rfl

theorem c1_wf_257 : checkGridWF 19 c1_g257 = true := rfl
def c1_t257 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_257 : checkBernTreeFast 19 BIAS1 c1_t257 c1_g257 = true := rfl
theorem c1_neg_257 : GridNeg 19 BIAS1 c1_g257 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t257 c1_g257 (checkGridWF_sound 19 c1_g257 c1_wf_257) c1_ok_257

theorem c1_wf_273 : checkGridWF 19 c1_g273 = true := rfl
theorem c1_r1_273 : rotGridNat 19 c1_g273 = c1_g273_r1 := rfl
theorem c1_r2_273 : rotGridNat 19 c1_g273_r1 = c1_g273_r2 := rfl
theorem c1_wf_273_r2 : checkGridWF 19 c1_g273_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_273 : angSplitGridFast c1_g273_r2 = (c1_g201, c1_g272) := rfl

theorem c1_wf_289 : checkGridWF 19 c1_g289 = true := rfl
def c1_t289 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_289 : checkBernTreeFast 19 BIAS1 c1_t289 c1_g289 = true := rfl
theorem c1_neg_289 : GridNeg 19 BIAS1 c1_g289 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t289 c1_g289 (checkGridWF_sound 19 c1_g289 c1_wf_289) c1_ok_289

theorem c1_wf_305 : checkGridWF 19 c1_g305 = true := rfl
theorem c1_r1_305 : rotGridNat 19 c1_g305 = c1_g305_r1 := rfl
theorem c1_wf_305_r1 : checkGridWF 19 c1_g305_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_305 : angSplitGridFast c1_g305_r1 = (c1_g281, c1_g304) := rfl

theorem c1_wf_321 : checkGridWF 19 c1_g321 = true := rfl
theorem c1_r1_321 : rotGridNat 19 c1_g321 = c1_g321_r1 := rfl
theorem c1_r2_321 : rotGridNat 19 c1_g321_r1 = c1_g321_r2 := rfl
theorem c1_wf_321_r2 : checkGridWF 19 c1_g321_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_321 : angSplitGridFast c1_g321_r2 = (c1_g309, c1_g320) := rfl

theorem c1_wf_337 : checkGridWF 19 c1_g337 = true := rfl
def c1_t337 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_337 : checkBernTreeFast 19 BIAS1 c1_t337 c1_g337 = true := rfl
theorem c1_neg_337 : GridNeg 19 BIAS1 c1_g337 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t337 c1_g337 (checkGridWF_sound 19 c1_g337 c1_wf_337) c1_ok_337

theorem c1_wf_353 : checkGridWF 19 c1_g353 = true := rfl
def c1_t353 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_353 : checkBernTreeFast 19 BIAS1 c1_t353 c1_g353 = true := rfl
theorem c1_neg_353 : GridNeg 19 BIAS1 c1_g353 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t353 c1_g353 (checkGridWF_sound 19 c1_g353 c1_wf_353) c1_ok_353

theorem c1_wf_369 : checkGridWF 19 c1_g369 = true := rfl
def c1_t369 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_369 : checkBernTreeFast 19 BIAS1 c1_t369 c1_g369 = true := rfl
theorem c1_neg_369 : GridNeg 19 BIAS1 c1_g369 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t369 c1_g369 (checkGridWF_sound 19 c1_g369 c1_wf_369) c1_ok_369

theorem c1_wf_385 : checkGridWF 19 c1_g385 = true := rfl
def c1_t385 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_385 : checkBernTreeFast 19 BIAS1 c1_t385 c1_g385 = true := rfl
theorem c1_neg_385 : GridNeg 19 BIAS1 c1_g385 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t385 c1_g385 (checkGridWF_sound 19 c1_g385 c1_wf_385) c1_ok_385

theorem c1_wf_401 : checkGridWF 19 c1_g401 = true := rfl
theorem c1_r1_401 : rotGridNat 19 c1_g401 = c1_g401_r1 := rfl
theorem c1_r2_401 : rotGridNat 19 c1_g401_r1 = c1_g401_r2 := rfl
theorem c1_wf_401_r2 : checkGridWF 19 c1_g401_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_401 : angSplitGridFast c1_g401_r2 = (c1_g399, c1_g400) := rfl

theorem c1_wf_417 : checkGridWF 19 c1_g417 = true := rfl
def c1_t417 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_417 : checkBernTreeFast 19 BIAS1 c1_t417 c1_g417 = true := rfl
theorem c1_neg_417 : GridNeg 19 BIAS1 c1_g417 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t417 c1_g417 (checkGridWF_sound 19 c1_g417 c1_wf_417) c1_ok_417

theorem c1_wf_433 : checkGridWF 19 c1_g433 = true := rfl
theorem c1_r1_433 : rotGridNat 19 c1_g433 = c1_g433_r1 := rfl
theorem c1_wf_433_r1 : checkGridWF 19 c1_g433_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_433 : angSplitGridFast c1_g433_r1 = (c1_g427, c1_g432) := rfl

end Tet
