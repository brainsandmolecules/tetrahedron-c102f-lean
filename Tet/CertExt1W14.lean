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
public import Tet.CertExt1Grids10
public import Tet.CertExt1Grids11
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids19
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids26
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

theorem c1_wf_13 : checkGridWF 19 c1_g13 = true := rfl
theorem c1_r1_13 : rotGridNat 19 c1_g13 = c1_g13_r1 := rfl
theorem c1_wf_13_r1 : checkGridWF 19 c1_g13_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_13 : angSplitGridFast c1_g13_r1 = (c1_g11, c1_g12) := rfl

theorem c1_wf_29 : checkGridWF 19 c1_g29 = true := rfl
def c1_t29 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_29 : checkBernTreeFast 19 BIAS1 c1_t29 c1_g29 = true := rfl
theorem c1_neg_29 : GridNeg 19 BIAS1 c1_g29 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t29 c1_g29 (checkGridWF_sound 19 c1_g29 c1_wf_29) c1_ok_29

theorem c1_wf_45 : checkGridWF 19 c1_g45 = true := rfl
def c1_t45 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_45 : checkBernTreeFast 19 BIAS1 c1_t45 c1_g45 = true := rfl
theorem c1_neg_45 : GridNeg 19 BIAS1 c1_g45 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t45 c1_g45 (checkGridWF_sound 19 c1_g45 c1_wf_45) c1_ok_45

theorem c1_wf_61 : checkGridWF 19 c1_g61 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_61 : radSplitGridNat c1_g61 = (c1_g51, c1_g60) := rfl

theorem c1_wf_77 : checkGridWF 19 c1_g77 = true := rfl
theorem c1_r1_77 : rotGridNat 19 c1_g77 = c1_g77_r1 := rfl
theorem c1_r2_77 : rotGridNat 19 c1_g77_r1 = c1_g77_r2 := rfl
theorem c1_wf_77_r2 : checkGridWF 19 c1_g77_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_77 : angSplitGridFast c1_g77_r2 = (c1_g75, c1_g76) := rfl

theorem c1_wf_93 : checkGridWF 19 c1_g93 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_93 : angSplitGridFast c1_g93 = (c1_g91, c1_g92) := rfl

theorem c1_wf_109 : checkGridWF 19 c1_g109 = true := rfl
def c1_t109 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_109 : checkBernTreeFast 19 BIAS1 c1_t109 c1_g109 = true := rfl
theorem c1_neg_109 : GridNeg 19 BIAS1 c1_g109 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t109 c1_g109 (checkGridWF_sound 19 c1_g109 c1_wf_109) c1_ok_109

theorem c1_wf_125 : checkGridWF 19 c1_g125 = true := rfl
def c1_t125 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_125 : checkBernTreeFast 19 BIAS1 c1_t125 c1_g125 = true := rfl
theorem c1_neg_125 : GridNeg 19 BIAS1 c1_g125 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t125 c1_g125 (checkGridWF_sound 19 c1_g125 c1_wf_125) c1_ok_125

theorem c1_wf_141 : checkGridWF 19 c1_g141 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_141 : radSplitGridNat c1_g141 = (c1_g129, c1_g140) := rfl

theorem c1_wf_157 : checkGridWF 19 c1_g157 = true := rfl
def c1_t157 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_157 : checkBernTreeFast 19 BIAS1 c1_t157 c1_g157 = true := rfl
theorem c1_neg_157 : GridNeg 19 BIAS1 c1_g157 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t157 c1_g157 (checkGridWF_sound 19 c1_g157 c1_wf_157) c1_ok_157

theorem c1_wf_173 : checkGridWF 19 c1_g173 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_173 : radSplitGridNat c1_g173 = (c1_g171, c1_g172) := rfl

theorem c1_wf_189 : checkGridWF 19 c1_g189 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_189 : radSplitGridNat c1_g189 = (c1_g187, c1_g188) := rfl

theorem c1_wf_205 : checkGridWF 19 c1_g205 = true := rfl
def c1_t205 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_205 : checkBernTreeFast 19 BIAS1 c1_t205 c1_g205 = true := rfl
theorem c1_neg_205 : GridNeg 19 BIAS1 c1_g205 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t205 c1_g205 (checkGridWF_sound 19 c1_g205 c1_wf_205) c1_ok_205

theorem c1_wf_221 : checkGridWF 19 c1_g221 = true := rfl
theorem c1_r1_221 : rotGridNat 19 c1_g221 = c1_g221_r1 := rfl
theorem c1_wf_221_r1 : checkGridWF 19 c1_g221_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_221 : angSplitGridFast c1_g221_r1 = (c1_g219, c1_g220) := rfl

theorem c1_wf_237 : checkGridWF 19 c1_g237 = true := rfl
def c1_t237 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_237 : checkBernTreeFast 19 BIAS1 c1_t237 c1_g237 = true := rfl
theorem c1_neg_237 : GridNeg 19 BIAS1 c1_g237 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t237 c1_g237 (checkGridWF_sound 19 c1_g237 c1_wf_237) c1_ok_237

theorem c1_wf_253 : checkGridWF 19 c1_g253 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_253 : radSplitGridNat c1_g253 = (c1_g251, c1_g252) := rfl

theorem c1_wf_269 : checkGridWF 19 c1_g269 = true := rfl
def c1_t269 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_269 : checkBernTreeFast 19 BIAS1 c1_t269 c1_g269 = true := rfl
theorem c1_neg_269 : GridNeg 19 BIAS1 c1_g269 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t269 c1_g269 (checkGridWF_sound 19 c1_g269 c1_wf_269) c1_ok_269

theorem c1_wf_285 : checkGridWF 19 c1_g285 = true := rfl
def c1_t285 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_285 : checkBernTreeFast 19 BIAS1 c1_t285 c1_g285 = true := rfl
theorem c1_neg_285 : GridNeg 19 BIAS1 c1_g285 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t285 c1_g285 (checkGridWF_sound 19 c1_g285 c1_wf_285) c1_ok_285

theorem c1_wf_301 : checkGridWF 19 c1_g301 = true := rfl
def c1_t301 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_301 : checkBernTreeFast 19 BIAS1 c1_t301 c1_g301 = true := rfl
theorem c1_neg_301 : GridNeg 19 BIAS1 c1_g301 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t301 c1_g301 (checkGridWF_sound 19 c1_g301 c1_wf_301) c1_ok_301

theorem c1_wf_317 : checkGridWF 19 c1_g317 = true := rfl
def c1_t317 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_317 : checkBernTreeFast 19 BIAS1 c1_t317 c1_g317 = true := rfl
theorem c1_neg_317 : GridNeg 19 BIAS1 c1_g317 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t317 c1_g317 (checkGridWF_sound 19 c1_g317 c1_wf_317) c1_ok_317

theorem c1_wf_333 : checkGridWF 19 c1_g333 = true := rfl
theorem c1_r1_333 : rotGridNat 19 c1_g333 = c1_g333_r1 := rfl
theorem c1_r2_333 : rotGridNat 19 c1_g333_r1 = c1_g333_r2 := rfl
theorem c1_wf_333_r2 : checkGridWF 19 c1_g333_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_333 : angSplitGridFast c1_g333_r2 = (c1_g331, c1_g332) := rfl

theorem c1_wf_349 : checkGridWF 19 c1_g349 = true := rfl
theorem c1_r1_349 : rotGridNat 19 c1_g349 = c1_g349_r1 := rfl
theorem c1_wf_349_r1 : checkGridWF 19 c1_g349_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_349 : angSplitGridFast c1_g349_r1 = (c1_g347, c1_g348) := rfl

theorem c1_wf_365 : checkGridWF 19 c1_g365 = true := rfl
theorem c1_r1_365 : rotGridNat 19 c1_g365 = c1_g365_r1 := rfl
theorem c1_r2_365 : rotGridNat 19 c1_g365_r1 = c1_g365_r2 := rfl
theorem c1_wf_365_r2 : checkGridWF 19 c1_g365_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_365 : angSplitGridFast c1_g365_r2 = (c1_g363, c1_g364) := rfl

theorem c1_wf_381 : checkGridWF 19 c1_g381 = true := rfl
theorem c1_r1_381 : rotGridNat 19 c1_g381 = c1_g381_r1 := rfl
theorem c1_wf_381_r1 : checkGridWF 19 c1_g381_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_381 : angSplitGridFast c1_g381_r1 = (c1_g375, c1_g380) := rfl

theorem c1_wf_397 : checkGridWF 19 c1_g397 = true := rfl
theorem c1_r1_397 : rotGridNat 19 c1_g397 = c1_g397_r1 := rfl
theorem c1_wf_397_r1 : checkGridWF 19 c1_g397_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_397 : angSplitGridFast c1_g397_r1 = (c1_g395, c1_g396) := rfl

theorem c1_wf_413 : checkGridWF 19 c1_g413 = true := rfl
theorem c1_r1_413 : rotGridNat 19 c1_g413 = c1_g413_r1 := rfl
theorem c1_wf_413_r1 : checkGridWF 19 c1_g413_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_413 : angSplitGridFast c1_g413_r1 = (c1_g383, c1_g412) := rfl

theorem c1_wf_429 : checkGridWF 19 c1_g429 = true := rfl
def c1_t429 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_429 : checkBernTreeFast 19 BIAS1 c1_t429 c1_g429 = true := rfl
theorem c1_neg_429 : GridNeg 19 BIAS1 c1_g429 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t429 c1_g429 (checkGridWF_sound 19 c1_g429 c1_wf_429) c1_ok_429

end Tet
