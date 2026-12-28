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

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_15 : checkGridWF 19 c1_g15 = true := rfl
theorem c1_r1_15 : rotGridNat 19 c1_g15 = c1_g15_r1 := rfl
theorem c1_r2_15 : rotGridNat 19 c1_g15_r1 = c1_g15_r2 := rfl
theorem c1_wf_15_r2 : checkGridWF 19 c1_g15_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_15 : angSplitGridFast c1_g15_r2 = (c1_g13, c1_g14) := rfl

theorem c1_wf_31 : checkGridWF 19 c1_g31 = true := rfl
def c1_t31 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_31 : checkBernTreeFast 19 BIAS1 c1_t31 c1_g31 = true := rfl
theorem c1_neg_31 : GridNeg 19 BIAS1 c1_g31 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t31 c1_g31 (checkGridWF_sound 19 c1_g31 c1_wf_31) c1_ok_31

theorem c1_wf_47 : checkGridWF 19 c1_g47 = true := rfl
def c1_t47 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_47 : checkBernTreeFast 19 BIAS1 c1_t47 c1_g47 = true := rfl
theorem c1_neg_47 : GridNeg 19 BIAS1 c1_g47 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t47 c1_g47 (checkGridWF_sound 19 c1_g47 c1_wf_47) c1_ok_47

theorem c1_wf_63 : checkGridWF 19 c1_g63 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_63 : angSplitGridFast c1_g63 = (c1_g55, c1_g62) := rfl

theorem c1_wf_79 : checkGridWF 19 c1_g79 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_79 : radSplitGridNat c1_g79 = (c1_g71, c1_g78) := rfl

theorem c1_wf_95 : checkGridWF 19 c1_g95 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_95 : angSplitGridFast c1_g95 = (c1_g83, c1_g94) := rfl

theorem c1_wf_111 : checkGridWF 19 c1_g111 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_111 : angSplitGridFast c1_g111 = (c1_g109, c1_g110) := rfl

theorem c1_wf_127 : checkGridWF 19 c1_g127 = true := rfl
theorem c1_r1_127 : rotGridNat 19 c1_g127 = c1_g127_r1 := rfl
theorem c1_r2_127 : rotGridNat 19 c1_g127_r1 = c1_g127_r2 := rfl
theorem c1_wf_127_r2 : checkGridWF 19 c1_g127_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_127 : angSplitGridFast c1_g127_r2 = (c1_g125, c1_g126) := rfl

theorem c1_wf_143 : checkGridWF 19 c1_g143 = true := rfl
theorem c1_r1_143 : rotGridNat 19 c1_g143 = c1_g143_r1 := rfl
theorem c1_r2_143 : rotGridNat 19 c1_g143_r1 = c1_g143_r2 := rfl
theorem c1_wf_143_r2 : checkGridWF 19 c1_g143_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_143 : angSplitGridFast c1_g143_r2 = (c1_g139, c1_g142) := rfl

theorem c1_wf_159 : checkGridWF 19 c1_g159 = true := rfl
def c1_t159 : BernTree := (.rot (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg)) .leafNeg))) .leafNeg)))))) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_159 : checkBernTreeFast 19 BIAS1 c1_t159 c1_g159 = true := rfl
theorem c1_neg_159 : GridNeg 19 BIAS1 c1_g159 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t159 c1_g159 (checkGridWF_sound 19 c1_g159 c1_wf_159) c1_ok_159

theorem c1_wf_175 : checkGridWF 19 c1_g175 = true := rfl
def c1_t175 : BernTree := (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_175 : checkBernTreeFast 19 BIAS1 c1_t175 c1_g175 = true := rfl
theorem c1_neg_175 : GridNeg 19 BIAS1 c1_g175 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t175 c1_g175 (checkGridWF_sound 19 c1_g175 c1_wf_175) c1_ok_175

theorem c1_wf_191 : checkGridWF 19 c1_g191 = true := rfl
def c1_t191 : BernTree := (.rot (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad (.rot (.rot (.splitE0 .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg)))))) (.rot (.rot (.splitE0 .leafNeg .leafNeg))))))) .leafNeg)) .leafNeg)))) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_191 : checkBernTreeFast 19 BIAS1 c1_t191 c1_g191 = true := rfl
theorem c1_neg_191 : GridNeg 19 BIAS1 c1_g191 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t191 c1_g191 (checkGridWF_sound 19 c1_g191 c1_wf_191) c1_ok_191

theorem c1_wf_207 : checkGridWF 19 c1_g207 = true := rfl
def c1_t207 : BernTree := (.splitE0 .leafNeg (.rot (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.rot (.rot (.splitE0 (.splitRad (.rot (.rot (.splitE0 .leafNeg .leafNeg))) (.rot (.rot (.splitE0 .leafNeg (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))))) .leafNeg))))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_207 : checkBernTreeFast 19 BIAS1 c1_t207 c1_g207 = true := rfl
theorem c1_neg_207 : GridNeg 19 BIAS1 c1_g207 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t207 c1_g207 (checkGridWF_sound 19 c1_g207 c1_wf_207) c1_ok_207

theorem c1_wf_223 : checkGridWF 19 c1_g223 = true := rfl
def c1_t223 : BernTree := (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_223 : checkBernTreeFast 19 BIAS1 c1_t223 c1_g223 = true := rfl
theorem c1_neg_223 : GridNeg 19 BIAS1 c1_g223 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t223 c1_g223 (checkGridWF_sound 19 c1_g223 c1_wf_223) c1_ok_223

theorem c1_wf_239 : checkGridWF 19 c1_g239 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_239 : radSplitGridNat c1_g239 = (c1_g237, c1_g238) := rfl

theorem c1_wf_255 : checkGridWF 19 c1_g255 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_255 : radSplitGridNat c1_g255 = (c1_g251, c1_g254) := rfl

theorem c1_wf_271 : checkGridWF 19 c1_g271 = true := rfl
def c1_t271 : BernTree := (.splitRad (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg)))) (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg)))) .leafNeg))))) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_271 : checkBernTreeFast 19 BIAS1 c1_t271 c1_g271 = true := rfl
theorem c1_neg_271 : GridNeg 19 BIAS1 c1_g271 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t271 c1_g271 (checkGridWF_sound 19 c1_g271 c1_wf_271) c1_ok_271

theorem c1_wf_287 : checkGridWF 19 c1_g287 = true := rfl
def c1_t287 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_287 : checkBernTreeFast 19 BIAS1 c1_t287 c1_g287 = true := rfl
theorem c1_neg_287 : GridNeg 19 BIAS1 c1_g287 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t287 c1_g287 (checkGridWF_sound 19 c1_g287 c1_wf_287) c1_ok_287

end Tet
