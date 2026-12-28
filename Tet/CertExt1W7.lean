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
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_6 : checkGridWF 19 c1_g6 = true := rfl
def c1_t6 : BernTree := (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.splitRad (.splitE0 .leafNeg (.splitE0 .leafNeg .leafNeg)) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_6 : checkBernTreeFast 19 BIAS1 c1_t6 c1_g6 = true := rfl
theorem c1_neg_6 : GridNeg 19 BIAS1 c1_g6 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t6 c1_g6 (checkGridWF_sound 19 c1_g6 c1_wf_6) c1_ok_6

theorem c1_wf_22 : checkGridWF 19 c1_g22 = true := rfl
def c1_t22 : BernTree := (.splitRad (.rot (.splitE0 (.splitRad (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg) .leafNeg)) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_22 : checkBernTreeFast 19 BIAS1 c1_t22 c1_g22 = true := rfl
theorem c1_neg_22 : GridNeg 19 BIAS1 c1_g22 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t22 c1_g22 (checkGridWF_sound 19 c1_g22 c1_wf_22) c1_ok_22

theorem c1_wf_38 : checkGridWF 19 c1_g38 = true := rfl
def c1_t38 : BernTree := (.splitRad (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad (.splitRad (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg) .leafNeg) .leafNeg))))) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_38 : checkBernTreeFast 19 BIAS1 c1_t38 c1_g38 = true := rfl
theorem c1_neg_38 : GridNeg 19 BIAS1 c1_g38 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t38 c1_g38 (checkGridWF_sound 19 c1_g38 c1_wf_38) c1_ok_38

theorem c1_wf_54 : checkGridWF 19 c1_g54 = true := rfl
def c1_t54 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_54 : checkBernTreeFast 19 BIAS1 c1_t54 c1_g54 = true := rfl
theorem c1_neg_54 : GridNeg 19 BIAS1 c1_g54 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t54 c1_g54 (checkGridWF_sound 19 c1_g54 c1_wf_54) c1_ok_54

theorem c1_wf_70 : checkGridWF 19 c1_g70 = true := rfl
def c1_t70 : BernTree := (.splitRad (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_70 : checkBernTreeFast 19 BIAS1 c1_t70 c1_g70 = true := rfl
theorem c1_neg_70 : GridNeg 19 BIAS1 c1_g70 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t70 c1_g70 (checkGridWF_sound 19 c1_g70 c1_wf_70) c1_ok_70

theorem c1_wf_86 : checkGridWF 19 c1_g86 = true := rfl
def c1_t86 : BernTree := (.splitRad .leafNeg (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_86 : checkBernTreeFast 19 BIAS1 c1_t86 c1_g86 = true := rfl
theorem c1_neg_86 : GridNeg 19 BIAS1 c1_g86 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t86 c1_g86 (checkGridWF_sound 19 c1_g86 c1_wf_86) c1_ok_86

theorem c1_wf_102 : checkGridWF 19 c1_g102 = true := rfl
def c1_t102 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_102 : checkBernTreeFast 19 BIAS1 c1_t102 c1_g102 = true := rfl
theorem c1_neg_102 : GridNeg 19 BIAS1 c1_g102 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t102 c1_g102 (checkGridWF_sound 19 c1_g102 c1_wf_102) c1_ok_102

theorem c1_wf_118 : checkGridWF 19 c1_g118 = true := rfl
theorem c1_r1_118 : rotGridNat 19 c1_g118 = c1_g118_r1 := rfl
theorem c1_r2_118 : rotGridNat 19 c1_g118_r1 = c1_g118_r2 := rfl
theorem c1_wf_118_r2 : checkGridWF 19 c1_g118_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_118 : angSplitGridFast c1_g118_r2 = (c1_g98, c1_g117) := rfl

theorem c1_wf_134 : checkGridWF 19 c1_g134 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_134 : radSplitGridNat c1_g134 = (c1_g130, c1_g133) := rfl

theorem c1_wf_150 : checkGridWF 19 c1_g150 = true := rfl
def c1_t150 : BernTree := (.splitRad (.rot (.splitE0 (.rot (.splitE0 .leafNeg (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.splitRad (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg)))) .leafNeg))))) .leafNeg)) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_150 : checkBernTreeFast 19 BIAS1 c1_t150 c1_g150 = true := rfl
theorem c1_neg_150 : GridNeg 19 BIAS1 c1_g150 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t150 c1_g150 (checkGridWF_sound 19 c1_g150 c1_wf_150) c1_ok_150

theorem c1_wf_166 : checkGridWF 19 c1_g166 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_166 : radSplitGridNat c1_g166 = (c1_g148, c1_g165) := rfl

theorem c1_wf_182 : checkGridWF 19 c1_g182 = true := rfl
def c1_t182 : BernTree := (.splitRad (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))) (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad (.splitRad .leafNeg .leafNeg) .leafNeg) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_182 : checkBernTreeFast 19 BIAS1 c1_t182 c1_g182 = true := rfl
theorem c1_neg_182 : GridNeg 19 BIAS1 c1_g182 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t182 c1_g182 (checkGridWF_sound 19 c1_g182 c1_wf_182) c1_ok_182

theorem c1_wf_198 : checkGridWF 19 c1_g198 = true := rfl
def c1_t198 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.rot (.rot (.splitE0 .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg)))))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_198 : checkBernTreeFast 19 BIAS1 c1_t198 c1_g198 = true := rfl
theorem c1_neg_198 : GridNeg 19 BIAS1 c1_g198 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t198 c1_g198 (checkGridWF_sound 19 c1_g198 c1_wf_198) c1_ok_198

theorem c1_wf_214 : checkGridWF 19 c1_g214 = true := rfl
def c1_t214 : BernTree := (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg))))) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_214 : checkBernTreeFast 19 BIAS1 c1_t214 c1_g214 = true := rfl
theorem c1_neg_214 : GridNeg 19 BIAS1 c1_g214 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t214 c1_g214 (checkGridWF_sound 19 c1_g214 c1_wf_214) c1_ok_214

theorem c1_wf_230 : checkGridWF 19 c1_g230 = true := rfl
def c1_t230 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.splitE0 (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg)) (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_230 : checkBernTreeFast 19 BIAS1 c1_t230 c1_g230 = true := rfl
theorem c1_neg_230 : GridNeg 19 BIAS1 c1_g230 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t230 c1_g230 (checkGridWF_sound 19 c1_g230 c1_wf_230) c1_ok_230

theorem c1_wf_246 : checkGridWF 19 c1_g246 = true := rfl
def c1_t246 : BernTree := (.rot (.splitE0 (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg) .leafNeg))) .leafNeg)) .leafNeg))))) .leafNeg) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_246 : checkBernTreeFast 19 BIAS1 c1_t246 c1_g246 = true := rfl
theorem c1_neg_246 : GridNeg 19 BIAS1 c1_g246 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t246 c1_g246 (checkGridWF_sound 19 c1_g246 c1_wf_246) c1_ok_246

theorem c1_wf_262 : checkGridWF 19 c1_g262 = true := rfl
theorem c1_r1_262 : rotGridNat 19 c1_g262 = c1_g262_r1 := rfl
theorem c1_wf_262_r1 : checkGridWF 19 c1_g262_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_262 : angSplitGridFast c1_g262_r1 = (c1_g260, c1_g261) := rfl

theorem c1_wf_278 : checkGridWF 19 c1_g278 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_278 : radSplitGridNat c1_g278 = (c1_g276, c1_g277) := rfl

theorem c1_wf_294 : checkGridWF 19 c1_g294 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_294 : radSplitGridNat c1_g294 = (c1_g52, c1_g293) := rfl

end Tet
