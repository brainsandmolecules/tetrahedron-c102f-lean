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
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_14 : checkGridWF 19 c1_g14 = true := rfl
def c1_t14 : BernTree := (.splitRad (.splitRad .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg))) (.splitRad (.rot (.splitE0 (.splitRad (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg) .leafNeg)) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_14 : checkBernTreeFast 19 BIAS1 c1_t14 c1_g14 = true := rfl
theorem c1_neg_14 : GridNeg 19 BIAS1 c1_g14 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t14 c1_g14 (checkGridWF_sound 19 c1_g14 c1_wf_14) c1_ok_14

theorem c1_wf_30 : checkGridWF 19 c1_g30 = true := rfl
theorem c1_r1_30 : rotGridNat 19 c1_g30 = c1_g30_r1 := rfl
theorem c1_r2_30 : rotGridNat 19 c1_g30_r1 = c1_g30_r2 := rfl
theorem c1_wf_30_r2 : checkGridWF 19 c1_g30_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_30 : angSplitGridFast c1_g30_r2 = (c1_g28, c1_g29) := rfl

theorem c1_wf_46 : checkGridWF 19 c1_g46 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_46 : angSplitGridFast c1_g46 = (c1_g44, c1_g45) := rfl

theorem c1_wf_62 : checkGridWF 19 c1_g62 = true := rfl
theorem c1_r1_62 : rotGridNat 19 c1_g62 = c1_g62_r1 := rfl
theorem c1_wf_62_r1 : checkGridWF 19 c1_g62_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_62 : angSplitGridFast c1_g62_r1 = (c1_g60, c1_g61) := rfl

theorem c1_wf_78 : checkGridWF 19 c1_g78 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_78 : radSplitGridNat c1_g78 = (c1_g72, c1_g77) := rfl

theorem c1_wf_94 : checkGridWF 19 c1_g94 = true := rfl
theorem c1_r1_94 : rotGridNat 19 c1_g94 = c1_g94_r1 := rfl
theorem c1_wf_94_r1 : checkGridWF 19 c1_g94_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_94 : angSplitGridFast c1_g94_r1 = (c1_g84, c1_g93) := rfl

theorem c1_wf_110 : checkGridWF 19 c1_g110 = true := rfl
def c1_t110 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_110 : checkBernTreeFast 19 BIAS1 c1_t110 c1_g110 = true := rfl
theorem c1_neg_110 : GridNeg 19 BIAS1 c1_g110 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t110 c1_g110 (checkGridWF_sound 19 c1_g110 c1_wf_110) c1_ok_110

theorem c1_wf_126 : checkGridWF 19 c1_g126 = true := rfl
def c1_t126 : BernTree := (.splitRad (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg) (.splitRad .leafNeg (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_126 : checkBernTreeFast 19 BIAS1 c1_t126 c1_g126 = true := rfl
theorem c1_neg_126 : GridNeg 19 BIAS1 c1_g126 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t126 c1_g126 (checkGridWF_sound 19 c1_g126 c1_wf_126) c1_ok_126

theorem c1_wf_142 : checkGridWF 19 c1_g142 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_142 : radSplitGridNat c1_g142 = (c1_g140, c1_g141) := rfl

theorem c1_wf_158 : checkGridWF 19 c1_g158 = true := rfl
def c1_t158 : BernTree := (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_158 : checkBernTreeFast 19 BIAS1 c1_t158 c1_g158 = true := rfl
theorem c1_neg_158 : GridNeg 19 BIAS1 c1_g158 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t158 c1_g158 (checkGridWF_sound 19 c1_g158 c1_wf_158) c1_ok_158

theorem c1_wf_174 : checkGridWF 19 c1_g174 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_174 : angSplitGridFast c1_g174 = (c1_g172, c1_g173) := rfl

theorem c1_wf_190 : checkGridWF 19 c1_g190 = true := rfl
def c1_t190 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_190 : checkBernTreeFast 19 BIAS1 c1_t190 c1_g190 = true := rfl
theorem c1_neg_190 : GridNeg 19 BIAS1 c1_g190 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t190 c1_g190 (checkGridWF_sound 19 c1_g190 c1_wf_190) c1_ok_190

theorem c1_wf_206 : checkGridWF 19 c1_g206 = true := rfl
def c1_t206 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_206 : checkBernTreeFast 19 BIAS1 c1_t206 c1_g206 = true := rfl
theorem c1_neg_206 : GridNeg 19 BIAS1 c1_g206 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t206 c1_g206 (checkGridWF_sound 19 c1_g206 c1_wf_206) c1_ok_206

theorem c1_wf_222 : checkGridWF 19 c1_g222 = true := rfl
def c1_t222 : BernTree := (.rot (.splitE0 .leafNeg (.splitE0 (.rot (.splitE0 (.splitRad (.splitE0 (.rot (.splitE0 (.rot (.splitE0 .leafNeg .leafNeg)) .leafNeg)) .leafNeg) (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_222 : checkBernTreeFast 19 BIAS1 c1_t222 c1_g222 = true := rfl
theorem c1_neg_222 : GridNeg 19 BIAS1 c1_g222 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t222 c1_g222 (checkGridWF_sound 19 c1_g222 c1_wf_222) c1_ok_222

theorem c1_wf_238 : checkGridWF 19 c1_g238 = true := rfl
def c1_t238 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_238 : checkBernTreeFast 19 BIAS1 c1_t238 c1_g238 = true := rfl
theorem c1_neg_238 : GridNeg 19 BIAS1 c1_g238 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t238 c1_g238 (checkGridWF_sound 19 c1_g238 c1_wf_238) c1_ok_238

theorem c1_wf_254 : checkGridWF 19 c1_g254 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_254 : angSplitGridFast c1_g254 = (c1_g252, c1_g253) := rfl

theorem c1_wf_270 : checkGridWF 19 c1_g270 = true := rfl
def c1_t270 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_270 : checkBernTreeFast 19 BIAS1 c1_t270 c1_g270 = true := rfl
theorem c1_neg_270 : GridNeg 19 BIAS1 c1_g270 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t270 c1_g270 (checkGridWF_sound 19 c1_g270 c1_wf_270) c1_ok_270

theorem c1_wf_286 : checkGridWF 19 c1_g286 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_286 : angSplitGridFast c1_g286 = (c1_g284, c1_g285) := rfl

end Tet
