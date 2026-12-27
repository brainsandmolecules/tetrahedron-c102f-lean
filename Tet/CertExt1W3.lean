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
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids19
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
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_2 : checkGridWF 19 c1_g2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_2 : angSplitGridFast c1_g2 = (c1_g0, c1_g1) := rfl

theorem c1_wf_18 : checkGridWF 19 c1_g18 = true := rfl
theorem c1_r1_18 : rotGridNat 19 c1_g18 = c1_g18_r1 := rfl
theorem c1_wf_18_r1 : checkGridWF 19 c1_g18_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_18 : angSplitGridFast c1_g18_r1 = (c1_g16, c1_g17) := rfl

theorem c1_wf_34 : checkGridWF 19 c1_g34 = true := rfl
def c1_t34 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_34 : checkBernTreeFast 19 BIAS1 c1_t34 c1_g34 = true := rfl
theorem c1_neg_34 : GridNeg 19 BIAS1 c1_g34 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t34 c1_g34 (checkGridWF_sound 19 c1_g34 c1_wf_34) c1_ok_34

theorem c1_wf_50 : checkGridWF 19 c1_g50 = true := rfl
def c1_t50 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_50 : checkBernTreeFast 19 BIAS1 c1_t50 c1_g50 = true := rfl
theorem c1_neg_50 : GridNeg 19 BIAS1 c1_g50 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t50 c1_g50 (checkGridWF_sound 19 c1_g50 c1_wf_50) c1_ok_50

theorem c1_wf_66 : checkGridWF 19 c1_g66 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_66 : radSplitGridNat c1_g66 = (c1_g36, c1_g65) := rfl

theorem c1_wf_82 : checkGridWF 19 c1_g82 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_82 : radSplitGridNat c1_g82 = (c1_g80, c1_g81) := rfl

theorem c1_wf_98 : checkGridWF 19 c1_g98 = true := rfl
def c1_t98 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_98 : checkBernTreeFast 19 BIAS1 c1_t98 c1_g98 = true := rfl
theorem c1_neg_98 : GridNeg 19 BIAS1 c1_g98 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t98 c1_g98 (checkGridWF_sound 19 c1_g98 c1_wf_98) c1_ok_98

theorem c1_wf_114 : checkGridWF 19 c1_g114 = true := rfl
theorem c1_r1_114 : rotGridNat 19 c1_g114 = c1_g114_r1 := rfl
theorem c1_wf_114_r1 : checkGridWF 19 c1_g114_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_114 : angSplitGridFast c1_g114_r1 = (c1_g112, c1_g113) := rfl

theorem c1_wf_130 : checkGridWF 19 c1_g130 = true := rfl
def c1_t130 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_130 : checkBernTreeFast 19 BIAS1 c1_t130 c1_g130 = true := rfl
theorem c1_neg_130 : GridNeg 19 BIAS1 c1_g130 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t130 c1_g130 (checkGridWF_sound 19 c1_g130 c1_wf_130) c1_ok_130

theorem c1_wf_146 : checkGridWF 19 c1_g146 = true := rfl
def c1_t146 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_146 : checkBernTreeFast 19 BIAS1 c1_t146 c1_g146 = true := rfl
theorem c1_neg_146 : GridNeg 19 BIAS1 c1_g146 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t146 c1_g146 (checkGridWF_sound 19 c1_g146 c1_wf_146) c1_ok_146

theorem c1_wf_162 : checkGridWF 19 c1_g162 = true := rfl
theorem c1_r1_162 : rotGridNat 19 c1_g162 = c1_g162_r1 := rfl
theorem c1_wf_162_r1 : checkGridWF 19 c1_g162_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_162 : angSplitGridFast c1_g162_r1 = (c1_g160, c1_g161) := rfl

theorem c1_wf_178 : checkGridWF 19 c1_g178 = true := rfl
theorem c1_r1_178 : rotGridNat 19 c1_g178 = c1_g178_r1 := rfl
theorem c1_wf_178_r1 : checkGridWF 19 c1_g178_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_178 : angSplitGridFast c1_g178_r1 = (c1_g176, c1_g177) := rfl

theorem c1_wf_194 : checkGridWF 19 c1_g194 = true := rfl
theorem c1_r1_194 : rotGridNat 19 c1_g194 = c1_g194_r1 := rfl
theorem c1_r2_194 : rotGridNat 19 c1_g194_r1 = c1_g194_r2 := rfl
theorem c1_wf_194_r2 : checkGridWF 19 c1_g194_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_194 : angSplitGridFast c1_g194_r2 = (c1_g186, c1_g193) := rfl

theorem c1_wf_210 : checkGridWF 19 c1_g210 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_210 : angSplitGridFast c1_g210 = (c1_g208, c1_g209) := rfl

theorem c1_wf_226 : checkGridWF 19 c1_g226 = true := rfl
theorem c1_r1_226 : rotGridNat 19 c1_g226 = c1_g226_r1 := rfl
theorem c1_r2_226 : rotGridNat 19 c1_g226_r1 = c1_g226_r2 := rfl
theorem c1_wf_226_r2 : checkGridWF 19 c1_g226_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_226 : angSplitGridFast c1_g226_r2 = (c1_g212, c1_g225) := rfl

theorem c1_wf_242 : checkGridWF 19 c1_g242 = true := rfl
def c1_t242 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_242 : checkBernTreeFast 19 BIAS1 c1_t242 c1_g242 = true := rfl
theorem c1_neg_242 : GridNeg 19 BIAS1 c1_g242 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t242 c1_g242 (checkGridWF_sound 19 c1_g242 c1_wf_242) c1_ok_242

theorem c1_wf_258 : checkGridWF 19 c1_g258 = true := rfl
theorem c1_r1_258 : rotGridNat 19 c1_g258 = c1_g258_r1 := rfl
theorem c1_r2_258 : rotGridNat 19 c1_g258_r1 = c1_g258_r2 := rfl
theorem c1_wf_258_r2 : checkGridWF 19 c1_g258_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_258 : angSplitGridFast c1_g258_r2 = (c1_g256, c1_g257) := rfl

theorem c1_wf_274 : checkGridWF 19 c1_g274 = true := rfl
def c1_t274 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_274 : checkBernTreeFast 19 BIAS1 c1_t274 c1_g274 = true := rfl
theorem c1_neg_274 : GridNeg 19 BIAS1 c1_g274 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t274 c1_g274 (checkGridWF_sound 19 c1_g274 c1_wf_274) c1_ok_274

theorem c1_wf_290 : checkGridWF 19 c1_g290 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_290 : angSplitGridFast c1_g290 = (c1_g288, c1_g289) := rfl

theorem c1_wf_306 : checkGridWF 19 c1_g306 = true := rfl
theorem c1_r1_306 : rotGridNat 19 c1_g306 = c1_g306_r1 := rfl
theorem c1_wf_306_r1 : checkGridWF 19 c1_g306_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_306 : angSplitGridFast c1_g306_r1 = (c1_g280, c1_g305) := rfl

theorem c1_wf_322 : checkGridWF 19 c1_g322 = true := rfl
def c1_t322 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_322 : checkBernTreeFast 19 BIAS1 c1_t322 c1_g322 = true := rfl
theorem c1_neg_322 : GridNeg 19 BIAS1 c1_g322 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t322 c1_g322 (checkGridWF_sound 19 c1_g322 c1_wf_322) c1_ok_322

theorem c1_wf_338 : checkGridWF 19 c1_g338 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_338 : radSplitGridNat c1_g338 = (c1_g336, c1_g337) := rfl

theorem c1_wf_354 : checkGridWF 19 c1_g354 = true := rfl
def c1_t354 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_354 : checkBernTreeFast 19 BIAS1 c1_t354 c1_g354 = true := rfl
theorem c1_neg_354 : GridNeg 19 BIAS1 c1_g354 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t354 c1_g354 (checkGridWF_sound 19 c1_g354 c1_wf_354) c1_ok_354

theorem c1_wf_370 : checkGridWF 19 c1_g370 = true := rfl
theorem c1_r1_370 : rotGridNat 19 c1_g370 = c1_g370_r1 := rfl
theorem c1_r2_370 : rotGridNat 19 c1_g370_r1 = c1_g370_r2 := rfl
theorem c1_wf_370_r2 : checkGridWF 19 c1_g370_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_370 : angSplitGridFast c1_g370_r2 = (c1_g368, c1_g369) := rfl

theorem c1_wf_386 : checkGridWF 19 c1_g386 = true := rfl
def c1_t386 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_386 : checkBernTreeFast 19 BIAS1 c1_t386 c1_g386 = true := rfl
theorem c1_neg_386 : GridNeg 19 BIAS1 c1_g386 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t386 c1_g386 (checkGridWF_sound 19 c1_g386 c1_wf_386) c1_ok_386

theorem c1_wf_402 : checkGridWF 19 c1_g402 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_402 : radSplitGridNat c1_g402 = (c1_g398, c1_g401) := rfl

theorem c1_wf_418 : checkGridWF 19 c1_g418 = true := rfl
def c1_t418 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_418 : checkBernTreeFast 19 BIAS1 c1_t418 c1_g418 = true := rfl
theorem c1_neg_418 : GridNeg 19 BIAS1 c1_g418 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t418 c1_g418 (checkGridWF_sound 19 c1_g418 c1_wf_418) c1_ok_418

theorem c1_wf_434 : checkGridWF 19 c1_g434 = true := rfl
def c1_t434 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_434 : checkBernTreeFast 19 BIAS1 c1_t434 c1_g434 = true := rfl
theorem c1_neg_434 : GridNeg 19 BIAS1 c1_g434 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t434 c1_g434 (checkGridWF_sound 19 c1_g434 c1_wf_434) c1_ok_434

end Tet
