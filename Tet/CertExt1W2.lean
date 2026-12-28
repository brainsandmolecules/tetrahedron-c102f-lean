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
public import Tet.CertExt1Grids25

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_1 : checkGridWF 19 c1_g1 = true := rfl
def c1_t1 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg) .leafNeg))))) .leafNeg))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_1 : checkBernTreeFast 19 BIAS1 c1_t1 c1_g1 = true := rfl
theorem c1_neg_1 : GridNeg 19 BIAS1 c1_g1 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t1 c1_g1 (checkGridWF_sound 19 c1_g1 c1_wf_1) c1_ok_1

theorem c1_wf_17 : checkGridWF 19 c1_g17 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_17 : angSplitGridFast c1_g17 = (c1_g15, c1_g16) := rfl

theorem c1_wf_33 : checkGridWF 19 c1_g33 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_33 : radSplitGridNat c1_g33 = (c1_g27, c1_g32) := rfl

theorem c1_wf_49 : checkGridWF 19 c1_g49 = true := rfl
theorem c1_r1_49 : rotGridNat 19 c1_g49 = c1_g49_r1 := rfl
theorem c1_wf_49_r1 : checkGridWF 19 c1_g49_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_49 : angSplitGridFast c1_g49_r1 = (c1_g41, c1_g48) := rfl

theorem c1_wf_65 : checkGridWF 19 c1_g65 = true := rfl
def c1_t65 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_65 : checkBernTreeFast 19 BIAS1 c1_t65 c1_g65 = true := rfl
theorem c1_neg_65 : GridNeg 19 BIAS1 c1_g65 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t65 c1_g65 (checkGridWF_sound 19 c1_g65 c1_wf_65) c1_ok_65

theorem c1_wf_81 : checkGridWF 19 c1_g81 = true := rfl
def c1_t81 : BernTree := (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_81 : checkBernTreeFast 19 BIAS1 c1_t81 c1_g81 = true := rfl
theorem c1_neg_81 : GridNeg 19 BIAS1 c1_g81 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t81 c1_g81 (checkGridWF_sound 19 c1_g81 c1_wf_81) c1_ok_81

theorem c1_wf_97 : checkGridWF 19 c1_g97 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_97 : radSplitGridNat c1_g97 = (c1_g81, c1_g96) := rfl

theorem c1_wf_113 : checkGridWF 19 c1_g113 = true := rfl
theorem c1_r1_113 : rotGridNat 19 c1_g113 = c1_g113_r1 := rfl
theorem c1_r2_113 : rotGridNat 19 c1_g113_r1 = c1_g113_r2 := rfl
theorem c1_wf_113_r2 : checkGridWF 19 c1_g113_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_113 : angSplitGridFast c1_g113_r2 = (c1_g111, c1_g112) := rfl

theorem c1_wf_129 : checkGridWF 19 c1_g129 = true := rfl
def c1_t129 : BernTree := (.splitRad .leafNeg (.splitE0 .leafNeg (.splitE0 (.rot (.splitE0 (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)) .leafNeg)) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_129 : checkBernTreeFast 19 BIAS1 c1_t129 c1_g129 = true := rfl
theorem c1_neg_129 : GridNeg 19 BIAS1 c1_g129 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t129 c1_g129 (checkGridWF_sound 19 c1_g129 c1_wf_129) c1_ok_129

theorem c1_wf_145 : checkGridWF 19 c1_g145 = true := rfl
theorem c1_r1_145 : rotGridNat 19 c1_g145 = c1_g145_r1 := rfl
theorem c1_wf_145_r1 : checkGridWF 19 c1_g145_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_145 : angSplitGridFast c1_g145_r1 = (c1_g143, c1_g144) := rfl

theorem c1_wf_161 : checkGridWF 19 c1_g161 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_161 : radSplitGridNat c1_g161 = (c1_g157, c1_g160) := rfl

theorem c1_wf_177 : checkGridWF 19 c1_g177 = true := rfl
def c1_t177 : BernTree := (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_177 : checkBernTreeFast 19 BIAS1 c1_t177 c1_g177 = true := rfl
theorem c1_neg_177 : GridNeg 19 BIAS1 c1_g177 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t177 c1_g177 (checkGridWF_sound 19 c1_g177 c1_wf_177) c1_ok_177

theorem c1_wf_193 : checkGridWF 19 c1_g193 = true := rfl
theorem c1_r1_193 : rotGridNat 19 c1_g193 = c1_g193_r1 := rfl
theorem c1_r2_193 : rotGridNat 19 c1_g193_r1 = c1_g193_r2 := rfl
theorem c1_wf_193_r2 : checkGridWF 19 c1_g193_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_193 : angSplitGridFast c1_g193_r2 = (c1_g189, c1_g192) := rfl

theorem c1_wf_209 : checkGridWF 19 c1_g209 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_209 : radSplitGridNat c1_g209 = (c1_g207, c1_g208) := rfl

theorem c1_wf_225 : checkGridWF 19 c1_g225 = true := rfl
def c1_t225 : BernTree := (.rot (.splitE0 (.rot (.splitE0 .leafNeg .leafNeg)) (.rot (.splitE0 .leafNeg .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_225 : checkBernTreeFast 19 BIAS1 c1_t225 c1_g225 = true := rfl
theorem c1_neg_225 : GridNeg 19 BIAS1 c1_g225 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t225 c1_g225 (checkGridWF_sound 19 c1_g225 c1_wf_225) c1_ok_225

theorem c1_wf_241 : checkGridWF 19 c1_g241 = true := rfl
theorem c1_r1_241 : rotGridNat 19 c1_g241 = c1_g241_r1 := rfl
theorem c1_wf_241_r1 : checkGridWF 19 c1_g241_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_241 : angSplitGridFast c1_g241_r1 = (c1_g239, c1_g240) := rfl

theorem c1_wf_257 : checkGridWF 19 c1_g257 = true := rfl
def c1_t257 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_257 : checkBernTreeFast 19 BIAS1 c1_t257 c1_g257 = true := rfl
theorem c1_neg_257 : GridNeg 19 BIAS1 c1_g257 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t257 c1_g257 (checkGridWF_sound 19 c1_g257 c1_wf_257) c1_ok_257

theorem c1_wf_273 : checkGridWF 19 c1_g273 = true := rfl
def c1_t273 : BernTree := (.splitRad (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)) (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_273 : checkBernTreeFast 19 BIAS1 c1_t273 c1_g273 = true := rfl
theorem c1_neg_273 : GridNeg 19 BIAS1 c1_g273 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t273 c1_g273 (checkGridWF_sound 19 c1_g273 c1_wf_273) c1_ok_273

theorem c1_wf_289 : checkGridWF 19 c1_g289 = true := rfl
theorem c1_r1_289 : rotGridNat 19 c1_g289 = c1_g289_r1 := rfl
theorem c1_wf_289_r1 : checkGridWF 19 c1_g289_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_289 : angSplitGridFast c1_g289_r1 = (c1_g267, c1_g288) := rfl

end Tet
