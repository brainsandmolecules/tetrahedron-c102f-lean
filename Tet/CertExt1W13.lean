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
public import Tet.CertExt1Grids10
public import Tet.CertExt1Grids11
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids19
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_12 : checkGridWF 19 c1_g12 = true := rfl
theorem c1_r1_12 : rotGridNat 19 c1_g12 = c1_g12_r1 := rfl
theorem c1_r2_12 : rotGridNat 19 c1_g12_r1 = c1_g12_r2 := rfl
theorem c1_wf_12_r2 : checkGridWF 19 c1_g12_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_12 : angSplitGridFast c1_g12_r2 = (c1_g10, c1_g11) := rfl

theorem c1_wf_28 : checkGridWF 19 c1_g28 = true := rfl
def c1_t28 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_28 : checkBernTreeFast 19 BIAS1 c1_t28 c1_g28 = true := rfl
theorem c1_neg_28 : GridNeg 19 BIAS1 c1_g28 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t28 c1_g28 (checkGridWF_sound 19 c1_g28 c1_wf_28) c1_ok_28

theorem c1_wf_44 : checkGridWF 19 c1_g44 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_44 : angSplitGridFast c1_g44 = (c1_g42, c1_g43) := rfl

theorem c1_wf_60 : checkGridWF 19 c1_g60 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_60 : radSplitGridNat c1_g60 = (c1_g58, c1_g59) := rfl

theorem c1_wf_76 : checkGridWF 19 c1_g76 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_76 : angSplitGridFast c1_g76 = (c1_g74, c1_g75) := rfl

theorem c1_wf_92 : checkGridWF 19 c1_g92 = true := rfl
def c1_t92 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_92 : checkBernTreeFast 19 BIAS1 c1_t92 c1_g92 = true := rfl
theorem c1_neg_92 : GridNeg 19 BIAS1 c1_g92 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t92 c1_g92 (checkGridWF_sound 19 c1_g92 c1_wf_92) c1_ok_92

theorem c1_wf_108 : checkGridWF 19 c1_g108 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_108 : angSplitGridFast c1_g108 = (c1_g100, c1_g107) := rfl

theorem c1_wf_124 : checkGridWF 19 c1_g124 = true := rfl
theorem c1_r1_124 : rotGridNat 19 c1_g124 = c1_g124_r1 := rfl
theorem c1_wf_124_r1 : checkGridWF 19 c1_g124_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_124 : angSplitGridFast c1_g124_r1 = (c1_g122, c1_g123) := rfl

theorem c1_wf_140 : checkGridWF 19 c1_g140 = true := rfl
def c1_t140 : BernTree := (.splitRad .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_140 : checkBernTreeFast 19 BIAS1 c1_t140 c1_g140 = true := rfl
theorem c1_neg_140 : GridNeg 19 BIAS1 c1_g140 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t140 c1_g140 (checkGridWF_sound 19 c1_g140 c1_wf_140) c1_ok_140

theorem c1_wf_156 : checkGridWF 19 c1_g156 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_156 : radSplitGridNat c1_g156 = (c1_g150, c1_g155) := rfl

theorem c1_wf_172 : checkGridWF 19 c1_g172 = true := rfl
def c1_t172 : BernTree := (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.splitRad (.rot (.splitE0 (.splitRad (.rot (.rot (.splitE0 .leafNeg .leafNeg))) (.rot (.rot (.splitE0 .leafNeg .leafNeg)))) (.splitRad .leafNeg .leafNeg))) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_172 : checkBernTreeFast 19 BIAS1 c1_t172 c1_g172 = true := rfl
theorem c1_neg_172 : GridNeg 19 BIAS1 c1_g172 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t172 c1_g172 (checkGridWF_sound 19 c1_g172 c1_wf_172) c1_ok_172

theorem c1_wf_188 : checkGridWF 19 c1_g188 = true := rfl
def c1_t188 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_188 : checkBernTreeFast 19 BIAS1 c1_t188 c1_g188 = true := rfl
theorem c1_neg_188 : GridNeg 19 BIAS1 c1_g188 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t188 c1_g188 (checkGridWF_sound 19 c1_g188 c1_wf_188) c1_ok_188

theorem c1_wf_204 : checkGridWF 19 c1_g204 = true := rfl
def c1_t204 : BernTree := (.splitRad .leafNeg (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 .leafNeg .leafNeg)) (.rot (.splitE0 .leafNeg .leafNeg)))))))) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_204 : checkBernTreeFast 19 BIAS1 c1_t204 c1_g204 = true := rfl
theorem c1_neg_204 : GridNeg 19 BIAS1 c1_g204 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t204 c1_g204 (checkGridWF_sound 19 c1_g204 c1_wf_204) c1_ok_204

theorem c1_wf_220 : checkGridWF 19 c1_g220 = true := rfl
theorem c1_r1_220 : rotGridNat 19 c1_g220 = c1_g220_r1 := rfl
theorem c1_r2_220 : rotGridNat 19 c1_g220_r1 = c1_g220_r2 := rfl
theorem c1_wf_220_r2 : checkGridWF 19 c1_g220_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_220 : angSplitGridFast c1_g220_r2 = (c1_g212, c1_g219) := rfl

theorem c1_wf_236 : checkGridWF 19 c1_g236 = true := rfl
def c1_t236 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_236 : checkBernTreeFast 19 BIAS1 c1_t236 c1_g236 = true := rfl
theorem c1_neg_236 : GridNeg 19 BIAS1 c1_g236 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t236 c1_g236 (checkGridWF_sound 19 c1_g236 c1_wf_236) c1_ok_236

theorem c1_wf_252 : checkGridWF 19 c1_g252 = true := rfl
def c1_t252 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_252 : checkBernTreeFast 19 BIAS1 c1_t252 c1_g252 = true := rfl
theorem c1_neg_252 : GridNeg 19 BIAS1 c1_g252 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t252 c1_g252 (checkGridWF_sound 19 c1_g252 c1_wf_252) c1_ok_252

theorem c1_wf_268 : checkGridWF 19 c1_g268 = true := rfl
def c1_t268 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_268 : checkBernTreeFast 19 BIAS1 c1_t268 c1_g268 = true := rfl
theorem c1_neg_268 : GridNeg 19 BIAS1 c1_g268 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t268 c1_g268 (checkGridWF_sound 19 c1_g268 c1_wf_268) c1_ok_268

theorem c1_wf_284 : checkGridWF 19 c1_g284 = true := rfl
theorem c1_r1_284 : rotGridNat 19 c1_g284 = c1_g284_r1 := rfl
theorem c1_r2_284 : rotGridNat 19 c1_g284_r1 = c1_g284_r2 := rfl
theorem c1_wf_284_r2 : checkGridWF 19 c1_g284_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_284 : angSplitGridFast c1_g284_r2 = (c1_g268, c1_g283) := rfl

end Tet
