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
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids19
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_12 : checkGridWF 19 c1_g12 = true := rfl
def c1_t12 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_12 : checkBernTreeFast 19 BIAS1 c1_t12 c1_g12 = true := rfl
theorem c1_neg_12 : GridNeg 19 BIAS1 c1_g12 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t12 c1_g12 (checkGridWF_sound 19 c1_g12 c1_wf_12) c1_ok_12

theorem c1_wf_28 : checkGridWF 19 c1_g28 = true := rfl
def c1_t28 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_28 : checkBernTreeFast 19 BIAS1 c1_t28 c1_g28 = true := rfl
theorem c1_neg_28 : GridNeg 19 BIAS1 c1_g28 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t28 c1_g28 (checkGridWF_sound 19 c1_g28 c1_wf_28) c1_ok_28

theorem c1_wf_44 : checkGridWF 19 c1_g44 = true := rfl
def c1_t44 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_44 : checkBernTreeFast 19 BIAS1 c1_t44 c1_g44 = true := rfl
theorem c1_neg_44 : GridNeg 19 BIAS1 c1_g44 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t44 c1_g44 (checkGridWF_sound 19 c1_g44 c1_wf_44) c1_ok_44

theorem c1_wf_60 : checkGridWF 19 c1_g60 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_60 : radSplitGridNat c1_g60 = (c1_g58, c1_g59) := rfl

theorem c1_wf_76 : checkGridWF 19 c1_g76 = true := rfl
def c1_t76 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_76 : checkBernTreeFast 19 BIAS1 c1_t76 c1_g76 = true := rfl
theorem c1_neg_76 : GridNeg 19 BIAS1 c1_g76 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t76 c1_g76 (checkGridWF_sound 19 c1_g76 c1_wf_76) c1_ok_76

theorem c1_wf_92 : checkGridWF 19 c1_g92 = true := rfl
def c1_t92 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_92 : checkBernTreeFast 19 BIAS1 c1_t92 c1_g92 = true := rfl
theorem c1_neg_92 : GridNeg 19 BIAS1 c1_g92 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t92 c1_g92 (checkGridWF_sound 19 c1_g92 c1_wf_92) c1_ok_92

theorem c1_wf_108 : checkGridWF 19 c1_g108 = true := rfl
def c1_t108 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_108 : checkBernTreeFast 19 BIAS1 c1_t108 c1_g108 = true := rfl
theorem c1_neg_108 : GridNeg 19 BIAS1 c1_g108 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t108 c1_g108 (checkGridWF_sound 19 c1_g108 c1_wf_108) c1_ok_108

theorem c1_wf_124 : checkGridWF 19 c1_g124 = true := rfl
theorem c1_r1_124 : rotGridNat 19 c1_g124 = c1_g124_r1 := rfl
theorem c1_r2_124 : rotGridNat 19 c1_g124_r1 = c1_g124_r2 := rfl
theorem c1_wf_124_r2 : checkGridWF 19 c1_g124_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_124 : angSplitGridFast c1_g124_r2 = (c1_g108, c1_g123) := rfl

theorem c1_wf_140 : checkGridWF 19 c1_g140 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_140 : angSplitGridFast c1_g140 = (c1_g138, c1_g139) := rfl

theorem c1_wf_156 : checkGridWF 19 c1_g156 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_156 : radSplitGridNat c1_g156 = (c1_g154, c1_g155) := rfl

theorem c1_wf_172 : checkGridWF 19 c1_g172 = true := rfl
def c1_t172 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_172 : checkBernTreeFast 19 BIAS1 c1_t172 c1_g172 = true := rfl
theorem c1_neg_172 : GridNeg 19 BIAS1 c1_g172 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t172 c1_g172 (checkGridWF_sound 19 c1_g172 c1_wf_172) c1_ok_172

theorem c1_wf_188 : checkGridWF 19 c1_g188 = true := rfl
def c1_t188 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_188 : checkBernTreeFast 19 BIAS1 c1_t188 c1_g188 = true := rfl
theorem c1_neg_188 : GridNeg 19 BIAS1 c1_g188 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t188 c1_g188 (checkGridWF_sound 19 c1_g188 c1_wf_188) c1_ok_188

theorem c1_wf_204 : checkGridWF 19 c1_g204 = true := rfl
theorem c1_r1_204 : rotGridNat 19 c1_g204 = c1_g204_r1 := rfl
theorem c1_r2_204 : rotGridNat 19 c1_g204_r1 = c1_g204_r2 := rfl
theorem c1_wf_204_r2 : checkGridWF 19 c1_g204_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_204 : angSplitGridFast c1_g204_r2 = (c1_g202, c1_g203) := rfl

theorem c1_wf_220 : checkGridWF 19 c1_g220 = true := rfl
def c1_t220 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_220 : checkBernTreeFast 19 BIAS1 c1_t220 c1_g220 = true := rfl
theorem c1_neg_220 : GridNeg 19 BIAS1 c1_g220 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t220 c1_g220 (checkGridWF_sound 19 c1_g220 c1_wf_220) c1_ok_220

theorem c1_wf_236 : checkGridWF 19 c1_g236 = true := rfl
theorem c1_r1_236 : rotGridNat 19 c1_g236 = c1_g236_r1 := rfl
theorem c1_r2_236 : rotGridNat 19 c1_g236_r1 = c1_g236_r2 := rfl
theorem c1_wf_236_r2 : checkGridWF 19 c1_g236_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_236 : angSplitGridFast c1_g236_r2 = (c1_g234, c1_g235) := rfl

theorem c1_wf_252 : checkGridWF 19 c1_g252 = true := rfl
def c1_t252 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_252 : checkBernTreeFast 19 BIAS1 c1_t252 c1_g252 = true := rfl
theorem c1_neg_252 : GridNeg 19 BIAS1 c1_g252 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t252 c1_g252 (checkGridWF_sound 19 c1_g252 c1_wf_252) c1_ok_252

theorem c1_wf_268 : checkGridWF 19 c1_g268 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_268 : radSplitGridNat c1_g268 = (c1_g236, c1_g267) := rfl

theorem c1_wf_284 : checkGridWF 19 c1_g284 = true := rfl
def c1_t284 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_284 : checkBernTreeFast 19 BIAS1 c1_t284 c1_g284 = true := rfl
theorem c1_neg_284 : GridNeg 19 BIAS1 c1_g284 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t284 c1_g284 (checkGridWF_sound 19 c1_g284 c1_wf_284) c1_ok_284

theorem c1_wf_300 : checkGridWF 19 c1_g300 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_300 : radSplitGridNat c1_g300 = (c1_g294, c1_g299) := rfl

theorem c1_wf_316 : checkGridWF 19 c1_g316 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_316 : radSplitGridNat c1_g316 = (c1_g314, c1_g315) := rfl

theorem c1_wf_332 : checkGridWF 19 c1_g332 = true := rfl
def c1_t332 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_332 : checkBernTreeFast 19 BIAS1 c1_t332 c1_g332 = true := rfl
theorem c1_neg_332 : GridNeg 19 BIAS1 c1_g332 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t332 c1_g332 (checkGridWF_sound 19 c1_g332 c1_wf_332) c1_ok_332

theorem c1_wf_348 : checkGridWF 19 c1_g348 = true := rfl
def c1_t348 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_348 : checkBernTreeFast 19 BIAS1 c1_t348 c1_g348 = true := rfl
theorem c1_neg_348 : GridNeg 19 BIAS1 c1_g348 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t348 c1_g348 (checkGridWF_sound 19 c1_g348 c1_wf_348) c1_ok_348

theorem c1_wf_364 : checkGridWF 19 c1_g364 = true := rfl
def c1_t364 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_364 : checkBernTreeFast 19 BIAS1 c1_t364 c1_g364 = true := rfl
theorem c1_neg_364 : GridNeg 19 BIAS1 c1_g364 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t364 c1_g364 (checkGridWF_sound 19 c1_g364 c1_wf_364) c1_ok_364

theorem c1_wf_380 : checkGridWF 19 c1_g380 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_380 : radSplitGridNat c1_g380 = (c1_g376, c1_g379) := rfl

theorem c1_wf_396 : checkGridWF 19 c1_g396 = true := rfl
def c1_t396 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_396 : checkBernTreeFast 19 BIAS1 c1_t396 c1_g396 = true := rfl
theorem c1_neg_396 : GridNeg 19 BIAS1 c1_g396 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t396 c1_g396 (checkGridWF_sound 19 c1_g396 c1_wf_396) c1_ok_396

theorem c1_wf_412 : checkGridWF 19 c1_g412 = true := rfl
theorem c1_r1_412 : rotGridNat 19 c1_g412 = c1_g412_r1 := rfl
theorem c1_wf_412_r1 : checkGridWF 19 c1_g412_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_412 : angSplitGridFast c1_g412_r1 = (c1_g410, c1_g411) := rfl

theorem c1_wf_428 : checkGridWF 19 c1_g428 = true := rfl
def c1_t428 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_428 : checkBernTreeFast 19 BIAS1 c1_t428 c1_g428 = true := rfl
theorem c1_neg_428 : GridNeg 19 BIAS1 c1_g428 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t428 c1_g428 (checkGridWF_sound 19 c1_g428 c1_wf_428) c1_ok_428

end Tet
