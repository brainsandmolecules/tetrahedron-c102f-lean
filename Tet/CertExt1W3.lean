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
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids25

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_2 : checkGridWF 19 c1_g2 = true := rfl
def c1_t2 : BernTree := (.rot (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_2 : checkBernTreeFast 19 BIAS1 c1_t2 c1_g2 = true := rfl
theorem c1_neg_2 : GridNeg 19 BIAS1 c1_g2 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t2 c1_g2 (checkGridWF_sound 19 c1_g2 c1_wf_2) c1_ok_2

theorem c1_wf_18 : checkGridWF 19 c1_g18 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_18 : radSplitGridNat c1_g18 = (c1_g12, c1_g17) := rfl

theorem c1_wf_34 : checkGridWF 19 c1_g34 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_34 : angSplitGridFast c1_g34 = (c1_g22, c1_g33) := rfl

theorem c1_wf_50 : checkGridWF 19 c1_g50 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_50 : angSplitGridFast c1_g50 = (c1_g40, c1_g49) := rfl

theorem c1_wf_66 : checkGridWF 19 c1_g66 = true := rfl
theorem c1_r1_66 : rotGridNat 19 c1_g66 = c1_g66_r1 := rfl
theorem c1_wf_66_r1 : checkGridWF 19 c1_g66_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_66 : angSplitGridFast c1_g66_r1 = (c1_g64, c1_g65) := rfl

theorem c1_wf_82 : checkGridWF 19 c1_g82 = true := rfl
def c1_t82 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_82 : checkBernTreeFast 19 BIAS1 c1_t82 c1_g82 = true := rfl
theorem c1_neg_82 : GridNeg 19 BIAS1 c1_g82 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t82 c1_g82 (checkGridWF_sound 19 c1_g82 c1_wf_82) c1_ok_82

theorem c1_wf_98 : checkGridWF 19 c1_g98 = true := rfl
theorem c1_r1_98 : rotGridNat 19 c1_g98 = c1_g98_r1 := rfl
theorem c1_r2_98 : rotGridNat 19 c1_g98_r1 = c1_g98_r2 := rfl
theorem c1_wf_98_r2 : checkGridWF 19 c1_g98_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_98 : angSplitGridFast c1_g98_r2 = (c1_g80, c1_g97) := rfl

theorem c1_wf_114 : checkGridWF 19 c1_g114 = true := rfl
def c1_t114 : BernTree := (.splitE0 (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg))) (.splitRad (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg) (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_114 : checkBernTreeFast 19 BIAS1 c1_t114 c1_g114 = true := rfl
theorem c1_neg_114 : GridNeg 19 BIAS1 c1_g114 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t114 c1_g114 (checkGridWF_sound 19 c1_g114 c1_wf_114) c1_ok_114

theorem c1_wf_130 : checkGridWF 19 c1_g130 = true := rfl
def c1_t130 : BernTree := (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.rot (.splitE0 (.splitRad .leafNeg (.splitRad .leafNeg .leafNeg)) .leafNeg)))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_130 : checkBernTreeFast 19 BIAS1 c1_t130 c1_g130 = true := rfl
theorem c1_neg_130 : GridNeg 19 BIAS1 c1_g130 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t130 c1_g130 (checkGridWF_sound 19 c1_g130 c1_wf_130) c1_ok_130

theorem c1_wf_146 : checkGridWF 19 c1_g146 = true := rfl
def c1_t146 : BernTree := (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.splitRad .leafNeg (.splitRad (.splitE0 (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg) .leafNeg))))) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_146 : checkBernTreeFast 19 BIAS1 c1_t146 c1_g146 = true := rfl
theorem c1_neg_146 : GridNeg 19 BIAS1 c1_g146 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t146 c1_g146 (checkGridWF_sound 19 c1_g146 c1_wf_146) c1_ok_146

theorem c1_wf_162 : checkGridWF 19 c1_g162 = true := rfl
theorem c1_r1_162 : rotGridNat 19 c1_g162 = c1_g162_r1 := rfl
theorem c1_r2_162 : rotGridNat 19 c1_g162_r1 = c1_g162_r2 := rfl
theorem c1_wf_162_r2 : checkGridWF 19 c1_g162_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_162 : angSplitGridFast c1_g162_r2 = (c1_g156, c1_g161) := rfl

theorem c1_wf_178 : checkGridWF 19 c1_g178 = true := rfl
def c1_t178 : BernTree := (.rot (.splitE0 .leafNeg (.splitRad (.splitE0 (.splitRad (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg) .leafNeg) .leafNeg) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_178 : checkBernTreeFast 19 BIAS1 c1_t178 c1_g178 = true := rfl
theorem c1_neg_178 : GridNeg 19 BIAS1 c1_g178 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t178 c1_g178 (checkGridWF_sound 19 c1_g178 c1_wf_178) c1_ok_178

theorem c1_wf_194 : checkGridWF 19 c1_g194 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_194 : radSplitGridNat c1_g194 = (c1_g188, c1_g193) := rfl

theorem c1_wf_210 : checkGridWF 19 c1_g210 = true := rfl
theorem c1_r1_210 : rotGridNat 19 c1_g210 = c1_g210_r1 := rfl
theorem c1_r2_210 : rotGridNat 19 c1_g210_r1 = c1_g210_r2 := rfl
theorem c1_wf_210_r2 : checkGridWF 19 c1_g210_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_210 : angSplitGridFast c1_g210_r2 = (c1_g206, c1_g209) := rfl

theorem c1_wf_226 : checkGridWF 19 c1_g226 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_226 : radSplitGridNat c1_g226 = (c1_g224, c1_g225) := rfl

theorem c1_wf_242 : checkGridWF 19 c1_g242 = true := rfl
theorem c1_r1_242 : rotGridNat 19 c1_g242 = c1_g242_r1 := rfl
theorem c1_wf_242_r1 : checkGridWF 19 c1_g242_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_242 : angSplitGridFast c1_g242_r1 = (c1_g228, c1_g241) := rfl

theorem c1_wf_258 : checkGridWF 19 c1_g258 = true := rfl
theorem c1_r1_258 : rotGridNat 19 c1_g258 = c1_g258_r1 := rfl
theorem c1_wf_258_r1 : checkGridWF 19 c1_g258_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_258 : angSplitGridFast c1_g258_r1 = (c1_g256, c1_g257) := rfl

theorem c1_wf_274 : checkGridWF 19 c1_g274 = true := rfl
theorem c1_r1_274 : rotGridNat 19 c1_g274 = c1_g274_r1 := rfl
theorem c1_wf_274_r1 : checkGridWF 19 c1_g274_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_274 : angSplitGridFast c1_g274_r1 = (c1_g272, c1_g273) := rfl

theorem c1_wf_290 : checkGridWF 19 c1_g290 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_290 : radSplitGridNat c1_g290 = (c1_g266, c1_g289) := rfl

end Tet
