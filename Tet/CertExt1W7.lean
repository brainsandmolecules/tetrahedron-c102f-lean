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

theorem c1_wf_6 : checkGridWF 19 c1_g6 = true := rfl
def c1_t6 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_6 : checkBernTreeFast 19 BIAS1 c1_t6 c1_g6 = true := rfl
theorem c1_neg_6 : GridNeg 19 BIAS1 c1_g6 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t6 c1_g6 (checkGridWF_sound 19 c1_g6 c1_wf_6) c1_ok_6

theorem c1_wf_22 : checkGridWF 19 c1_g22 = true := rfl
def c1_t22 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_22 : checkBernTreeFast 19 BIAS1 c1_t22 c1_g22 = true := rfl
theorem c1_neg_22 : GridNeg 19 BIAS1 c1_g22 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t22 c1_g22 (checkGridWF_sound 19 c1_g22 c1_wf_22) c1_ok_22

theorem c1_wf_38 : checkGridWF 19 c1_g38 = true := rfl
def c1_t38 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_38 : checkBernTreeFast 19 BIAS1 c1_t38 c1_g38 = true := rfl
theorem c1_neg_38 : GridNeg 19 BIAS1 c1_g38 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t38 c1_g38 (checkGridWF_sound 19 c1_g38 c1_wf_38) c1_ok_38

theorem c1_wf_54 : checkGridWF 19 c1_g54 = true := rfl
def c1_t54 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_54 : checkBernTreeFast 19 BIAS1 c1_t54 c1_g54 = true := rfl
theorem c1_neg_54 : GridNeg 19 BIAS1 c1_g54 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t54 c1_g54 (checkGridWF_sound 19 c1_g54 c1_wf_54) c1_ok_54

theorem c1_wf_70 : checkGridWF 19 c1_g70 = true := rfl
def c1_t70 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_70 : checkBernTreeFast 19 BIAS1 c1_t70 c1_g70 = true := rfl
theorem c1_neg_70 : GridNeg 19 BIAS1 c1_g70 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t70 c1_g70 (checkGridWF_sound 19 c1_g70 c1_wf_70) c1_ok_70

theorem c1_wf_86 : checkGridWF 19 c1_g86 = true := rfl
theorem c1_r1_86 : rotGridNat 19 c1_g86 = c1_g86_r1 := rfl
theorem c1_r2_86 : rotGridNat 19 c1_g86_r1 = c1_g86_r2 := rfl
theorem c1_wf_86_r2 : checkGridWF 19 c1_g86_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_86 : angSplitGridFast c1_g86_r2 = (c1_g84, c1_g85) := rfl

theorem c1_wf_102 : checkGridWF 19 c1_g102 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_102 : radSplitGridNat c1_g102 = (c1_g96, c1_g101) := rfl

theorem c1_wf_118 : checkGridWF 19 c1_g118 = true := rfl
def c1_t118 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_118 : checkBernTreeFast 19 BIAS1 c1_t118 c1_g118 = true := rfl
theorem c1_neg_118 : GridNeg 19 BIAS1 c1_g118 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t118 c1_g118 (checkGridWF_sound 19 c1_g118 c1_wf_118) c1_ok_118

theorem c1_wf_134 : checkGridWF 19 c1_g134 = true := rfl
theorem c1_r1_134 : rotGridNat 19 c1_g134 = c1_g134_r1 := rfl
theorem c1_wf_134_r1 : checkGridWF 19 c1_g134_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_134 : angSplitGridFast c1_g134_r1 = (c1_g132, c1_g133) := rfl

theorem c1_wf_150 : checkGridWF 19 c1_g150 = true := rfl
def c1_t150 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_150 : checkBernTreeFast 19 BIAS1 c1_t150 c1_g150 = true := rfl
theorem c1_neg_150 : GridNeg 19 BIAS1 c1_g150 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t150 c1_g150 (checkGridWF_sound 19 c1_g150 c1_wf_150) c1_ok_150

theorem c1_wf_166 : checkGridWF 19 c1_g166 = true := rfl
def c1_t166 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_166 : checkBernTreeFast 19 BIAS1 c1_t166 c1_g166 = true := rfl
theorem c1_neg_166 : GridNeg 19 BIAS1 c1_g166 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t166 c1_g166 (checkGridWF_sound 19 c1_g166 c1_wf_166) c1_ok_166

theorem c1_wf_182 : checkGridWF 19 c1_g182 = true := rfl
def c1_t182 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_182 : checkBernTreeFast 19 BIAS1 c1_t182 c1_g182 = true := rfl
theorem c1_neg_182 : GridNeg 19 BIAS1 c1_g182 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t182 c1_g182 (checkGridWF_sound 19 c1_g182 c1_wf_182) c1_ok_182

theorem c1_wf_198 : checkGridWF 19 c1_g198 = true := rfl
def c1_t198 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_198 : checkBernTreeFast 19 BIAS1 c1_t198 c1_g198 = true := rfl
theorem c1_neg_198 : GridNeg 19 BIAS1 c1_g198 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t198 c1_g198 (checkGridWF_sound 19 c1_g198 c1_wf_198) c1_ok_198

theorem c1_wf_214 : checkGridWF 19 c1_g214 = true := rfl
def c1_t214 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_214 : checkBernTreeFast 19 BIAS1 c1_t214 c1_g214 = true := rfl
theorem c1_neg_214 : GridNeg 19 BIAS1 c1_g214 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t214 c1_g214 (checkGridWF_sound 19 c1_g214 c1_wf_214) c1_ok_214

theorem c1_wf_230 : checkGridWF 19 c1_g230 = true := rfl
def c1_t230 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_230 : checkBernTreeFast 19 BIAS1 c1_t230 c1_g230 = true := rfl
theorem c1_neg_230 : GridNeg 19 BIAS1 c1_g230 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t230 c1_g230 (checkGridWF_sound 19 c1_g230 c1_wf_230) c1_ok_230

theorem c1_wf_246 : checkGridWF 19 c1_g246 = true := rfl
def c1_t246 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_246 : checkBernTreeFast 19 BIAS1 c1_t246 c1_g246 = true := rfl
theorem c1_neg_246 : GridNeg 19 BIAS1 c1_g246 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t246 c1_g246 (checkGridWF_sound 19 c1_g246 c1_wf_246) c1_ok_246

theorem c1_wf_262 : checkGridWF 19 c1_g262 = true := rfl
def c1_t262 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_262 : checkBernTreeFast 19 BIAS1 c1_t262 c1_g262 = true := rfl
theorem c1_neg_262 : GridNeg 19 BIAS1 c1_g262 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t262 c1_g262 (checkGridWF_sound 19 c1_g262 c1_wf_262) c1_ok_262

theorem c1_wf_278 : checkGridWF 19 c1_g278 = true := rfl
theorem c1_r1_278 : rotGridNat 19 c1_g278 = c1_g278_r1 := rfl
theorem c1_wf_278_r1 : checkGridWF 19 c1_g278_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_278 : angSplitGridFast c1_g278_r1 = (c1_g276, c1_g277) := rfl

theorem c1_wf_294 : checkGridWF 19 c1_g294 = true := rfl
def c1_t294 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_294 : checkBernTreeFast 19 BIAS1 c1_t294 c1_g294 = true := rfl
theorem c1_neg_294 : GridNeg 19 BIAS1 c1_g294 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t294 c1_g294 (checkGridWF_sound 19 c1_g294 c1_wf_294) c1_ok_294

theorem c1_wf_310 : checkGridWF 19 c1_g310 = true := rfl
def c1_t310 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_310 : checkBernTreeFast 19 BIAS1 c1_t310 c1_g310 = true := rfl
theorem c1_neg_310 : GridNeg 19 BIAS1 c1_g310 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t310 c1_g310 (checkGridWF_sound 19 c1_g310 c1_wf_310) c1_ok_310

theorem c1_wf_326 : checkGridWF 19 c1_g326 = true := rfl
def c1_t326 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_326 : checkBernTreeFast 19 BIAS1 c1_t326 c1_g326 = true := rfl
theorem c1_neg_326 : GridNeg 19 BIAS1 c1_g326 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t326 c1_g326 (checkGridWF_sound 19 c1_g326 c1_wf_326) c1_ok_326

theorem c1_wf_342 : checkGridWF 19 c1_g342 = true := rfl
def c1_t342 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_342 : checkBernTreeFast 19 BIAS1 c1_t342 c1_g342 = true := rfl
theorem c1_neg_342 : GridNeg 19 BIAS1 c1_g342 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t342 c1_g342 (checkGridWF_sound 19 c1_g342 c1_wf_342) c1_ok_342

theorem c1_wf_358 : checkGridWF 19 c1_g358 = true := rfl
theorem c1_r1_358 : rotGridNat 19 c1_g358 = c1_g358_r1 := rfl
theorem c1_r2_358 : rotGridNat 19 c1_g358_r1 = c1_g358_r2 := rfl
theorem c1_wf_358_r2 : checkGridWF 19 c1_g358_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_358 : angSplitGridFast c1_g358_r2 = (c1_g356, c1_g357) := rfl

theorem c1_wf_374 : checkGridWF 19 c1_g374 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_374 : radSplitGridNat c1_g374 = (c1_g372, c1_g373) := rfl

theorem c1_wf_390 : checkGridWF 19 c1_g390 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_390 : radSplitGridNat c1_g390 = (c1_g388, c1_g389) := rfl

theorem c1_wf_406 : checkGridWF 19 c1_g406 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_406 : radSplitGridNat c1_g406 = (c1_g392, c1_g405) := rfl

theorem c1_wf_422 : checkGridWF 19 c1_g422 = true := rfl
theorem c1_r1_422 : rotGridNat 19 c1_g422 = c1_g422_r1 := rfl
theorem c1_r2_422 : rotGridNat 19 c1_g422_r1 = c1_g422_r2 := rfl
theorem c1_wf_422_r2 : checkGridWF 19 c1_g422_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_422 : angSplitGridFast c1_g422_r2 = (c1_g416, c1_g421) := rfl

theorem c1_wf_438 : checkGridWF 19 c1_g438 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_438 : radSplitGridNat c1_g438 = (c1_g308, c1_g437) := rfl

end Tet
