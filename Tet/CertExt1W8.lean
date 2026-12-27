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
public import Tet.CertExt1Grids7
public import Tet.CertExt1Grids8
public import Tet.CertExt1Grids9
public import Tet.CertExt1Grids10
public import Tet.CertExt1Grids11
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids36
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_7 : checkGridWF 19 c1_g7 = true := rfl
def c1_t7 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_7 : checkBernTreeFast 19 BIAS1 c1_t7 c1_g7 = true := rfl
theorem c1_neg_7 : GridNeg 19 BIAS1 c1_g7 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t7 c1_g7 (checkGridWF_sound 19 c1_g7 c1_wf_7) c1_ok_7

theorem c1_wf_23 : checkGridWF 19 c1_g23 = true := rfl
theorem c1_r1_23 : rotGridNat 19 c1_g23 = c1_g23_r1 := rfl
theorem c1_r2_23 : rotGridNat 19 c1_g23_r1 = c1_g23_r2 := rfl
theorem c1_wf_23_r2 : checkGridWF 19 c1_g23_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_23 : angSplitGridFast c1_g23_r2 = (c1_g21, c1_g22) := rfl

theorem c1_wf_39 : checkGridWF 19 c1_g39 = true := rfl
def c1_t39 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_39 : checkBernTreeFast 19 BIAS1 c1_t39 c1_g39 = true := rfl
theorem c1_neg_39 : GridNeg 19 BIAS1 c1_g39 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t39 c1_g39 (checkGridWF_sound 19 c1_g39 c1_wf_39) c1_ok_39

theorem c1_wf_55 : checkGridWF 19 c1_g55 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_55 : radSplitGridNat c1_g55 = (c1_g53, c1_g54) := rfl

theorem c1_wf_71 : checkGridWF 19 c1_g71 = true := rfl
def c1_t71 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_71 : checkBernTreeFast 19 BIAS1 c1_t71 c1_g71 = true := rfl
theorem c1_neg_71 : GridNeg 19 BIAS1 c1_g71 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t71 c1_g71 (checkGridWF_sound 19 c1_g71 c1_wf_71) c1_ok_71

theorem c1_wf_87 : checkGridWF 19 c1_g87 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_87 : radSplitGridNat c1_g87 = (c1_g83, c1_g86) := rfl

theorem c1_wf_103 : checkGridWF 19 c1_g103 = true := rfl
theorem c1_r1_103 : rotGridNat 19 c1_g103 = c1_g103_r1 := rfl
theorem c1_wf_103_r1 : checkGridWF 19 c1_g103_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_103 : angSplitGridFast c1_g103_r1 = (c1_g95, c1_g102) := rfl

theorem c1_wf_119 : checkGridWF 19 c1_g119 = true := rfl
theorem c1_r1_119 : rotGridNat 19 c1_g119 = c1_g119_r1 := rfl
theorem c1_wf_119_r1 : checkGridWF 19 c1_g119_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_119 : angSplitGridFast c1_g119_r1 = (c1_g117, c1_g118) := rfl

theorem c1_wf_135 : checkGridWF 19 c1_g135 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_135 : angSplitGridFast c1_g135 = (c1_g131, c1_g134) := rfl

theorem c1_wf_151 : checkGridWF 19 c1_g151 = true := rfl
def c1_t151 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_151 : checkBernTreeFast 19 BIAS1 c1_t151 c1_g151 = true := rfl
theorem c1_neg_151 : GridNeg 19 BIAS1 c1_g151 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t151 c1_g151 (checkGridWF_sound 19 c1_g151 c1_wf_151) c1_ok_151

theorem c1_wf_167 : checkGridWF 19 c1_g167 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_167 : angSplitGridFast c1_g167 = (c1_g165, c1_g166) := rfl

theorem c1_wf_183 : checkGridWF 19 c1_g183 = true := rfl
def c1_t183 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_183 : checkBernTreeFast 19 BIAS1 c1_t183 c1_g183 = true := rfl
theorem c1_neg_183 : GridNeg 19 BIAS1 c1_g183 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t183 c1_g183 (checkGridWF_sound 19 c1_g183 c1_wf_183) c1_ok_183

theorem c1_wf_199 : checkGridWF 19 c1_g199 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_199 : angSplitGridFast c1_g199 = (c1_g197, c1_g198) := rfl

theorem c1_wf_215 : checkGridWF 19 c1_g215 = true := rfl
def c1_t215 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_215 : checkBernTreeFast 19 BIAS1 c1_t215 c1_g215 = true := rfl
theorem c1_neg_215 : GridNeg 19 BIAS1 c1_g215 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t215 c1_g215 (checkGridWF_sound 19 c1_g215 c1_wf_215) c1_ok_215

theorem c1_wf_231 : checkGridWF 19 c1_g231 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_231 : radSplitGridNat c1_g231 = (c1_g229, c1_g230) := rfl

theorem c1_wf_247 : checkGridWF 19 c1_g247 = true := rfl
def c1_t247 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_247 : checkBernTreeFast 19 BIAS1 c1_t247 c1_g247 = true := rfl
theorem c1_neg_247 : GridNeg 19 BIAS1 c1_g247 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t247 c1_g247 (checkGridWF_sound 19 c1_g247 c1_wf_247) c1_ok_247

theorem c1_wf_263 : checkGridWF 19 c1_g263 = true := rfl
theorem c1_r1_263 : rotGridNat 19 c1_g263 = c1_g263_r1 := rfl
theorem c1_wf_263_r1 : checkGridWF 19 c1_g263_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_263 : angSplitGridFast c1_g263_r1 = (c1_g261, c1_g262) := rfl

theorem c1_wf_279 : checkGridWF 19 c1_g279 = true := rfl
theorem c1_r1_279 : rotGridNat 19 c1_g279 = c1_g279_r1 := rfl
theorem c1_wf_279_r1 : checkGridWF 19 c1_g279_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_279 : angSplitGridFast c1_g279_r1 = (c1_g275, c1_g278) := rfl

theorem c1_wf_295 : checkGridWF 19 c1_g295 = true := rfl
def c1_t295 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_295 : checkBernTreeFast 19 BIAS1 c1_t295 c1_g295 = true := rfl
theorem c1_neg_295 : GridNeg 19 BIAS1 c1_g295 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t295 c1_g295 (checkGridWF_sound 19 c1_g295 c1_wf_295) c1_ok_295

theorem c1_wf_311 : checkGridWF 19 c1_g311 = true := rfl
def c1_t311 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_311 : checkBernTreeFast 19 BIAS1 c1_t311 c1_g311 = true := rfl
theorem c1_neg_311 : GridNeg 19 BIAS1 c1_g311 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t311 c1_g311 (checkGridWF_sound 19 c1_g311 c1_wf_311) c1_ok_311

theorem c1_wf_327 : checkGridWF 19 c1_g327 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_327 : radSplitGridNat c1_g327 = (c1_g325, c1_g326) := rfl

theorem c1_wf_343 : checkGridWF 19 c1_g343 = true := rfl
def c1_t343 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_343 : checkBernTreeFast 19 BIAS1 c1_t343 c1_g343 = true := rfl
theorem c1_neg_343 : GridNeg 19 BIAS1 c1_g343 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t343 c1_g343 (checkGridWF_sound 19 c1_g343 c1_wf_343) c1_ok_343

theorem c1_wf_359 : checkGridWF 19 c1_g359 = true := rfl
theorem c1_r1_359 : rotGridNat 19 c1_g359 = c1_g359_r1 := rfl
theorem c1_r2_359 : rotGridNat 19 c1_g359_r1 = c1_g359_r2 := rfl
theorem c1_wf_359_r2 : checkGridWF 19 c1_g359_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_359 : angSplitGridFast c1_g359_r2 = (c1_g355, c1_g358) := rfl

theorem c1_wf_375 : checkGridWF 19 c1_g375 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_375 : angSplitGridFast c1_g375 = (c1_g371, c1_g374) := rfl

theorem c1_wf_391 : checkGridWF 19 c1_g391 = true := rfl
theorem c1_r1_391 : rotGridNat 19 c1_g391 = c1_g391_r1 := rfl
theorem c1_r2_391 : rotGridNat 19 c1_g391_r1 = c1_g391_r2 := rfl
theorem c1_wf_391_r2 : checkGridWF 19 c1_g391_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_391 : angSplitGridFast c1_g391_r2 = (c1_g385, c1_g390) := rfl

theorem c1_wf_407 : checkGridWF 19 c1_g407 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_407 : radSplitGridNat c1_g407 = (c1_g391, c1_g406) := rfl

theorem c1_wf_423 : checkGridWF 19 c1_g423 = true := rfl
def c1_t423 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_423 : checkBernTreeFast 19 BIAS1 c1_t423 c1_g423 = true := rfl
theorem c1_neg_423 : GridNeg 19 BIAS1 c1_g423 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t423 c1_g423 (checkGridWF_sound 19 c1_g423 c1_wf_423) c1_ok_423

theorem c1_wf_439 : checkGridWF 19 c1_g439 = true := rfl
theorem c1_r1_439 : rotGridNat 19 c1_g439 = c1_g439_r1 := rfl
theorem c1_r2_439 : rotGridNat 19 c1_g439_r1 = c1_g439_r2 := rfl
theorem c1_wf_439_r2 : checkGridWF 19 c1_g439_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_439 : angSplitGridFast c1_g439_r2 = (c1_g145, c1_g438) := rfl

end Tet
