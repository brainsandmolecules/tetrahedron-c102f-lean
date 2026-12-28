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
public import Tet.CertExt1Grids8
public import Tet.CertExt1Grids9
public import Tet.CertExt1Grids10
public import Tet.CertExt1Grids12
public import Tet.CertExt1Grids13
public import Tet.CertExt1Grids14
public import Tet.CertExt1Grids15
public import Tet.CertExt1Grids16
public import Tet.CertExt1Grids17
public import Tet.CertExt1Grids18
public import Tet.CertExt1Grids20
public import Tet.CertExt1Grids21
public import Tet.CertExt1Grids22
public import Tet.CertExt1Grids23
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_4 : checkGridWF 19 c1_g4 = true := rfl
theorem c1_r1_4 : rotGridNat 19 c1_g4 = c1_g4_r1 := rfl
theorem c1_r2_4 : rotGridNat 19 c1_g4_r1 = c1_g4_r2 := rfl
theorem c1_wf_4_r2 : checkGridWF 19 c1_g4_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_4 : angSplitGridFast c1_g4_r2 = (c1_g0, c1_g3) := rfl

theorem c1_wf_20 : checkGridWF 19 c1_g20 = true := rfl
def c1_t20 : BernTree := (.splitE0 (.splitRad (.rot (.rot (.splitE0 .leafNeg .leafNeg))) (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))) .leafNeg))) (.rot (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg .leafNeg)))))))) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_20 : checkBernTreeFast 19 BIAS1 c1_t20 c1_g20 = true := rfl
theorem c1_neg_20 : GridNeg 19 BIAS1 c1_g20 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t20 c1_g20 (checkGridWF_sound 19 c1_g20 c1_wf_20) c1_ok_20

theorem c1_wf_36 : checkGridWF 19 c1_g36 = true := rfl
theorem c1_r1_36 : rotGridNat 19 c1_g36 = c1_g36_r1 := rfl
theorem c1_wf_36_r1 : checkGridWF 19 c1_g36_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_36 : angSplitGridFast c1_g36_r1 = (c1_g18, c1_g35) := rfl

theorem c1_wf_52 : checkGridWF 19 c1_g52 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_52 : radSplitGridNat c1_g52 = (c1_g4, c1_g51) := rfl

theorem c1_wf_68 : checkGridWF 19 c1_g68 = true := rfl
def c1_t68 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_68 : checkBernTreeFast 19 BIAS1 c1_t68 c1_g68 = true := rfl
theorem c1_neg_68 : GridNeg 19 BIAS1 c1_g68 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t68 c1_g68 (checkGridWF_sound 19 c1_g68 c1_wf_68) c1_ok_68

theorem c1_wf_84 : checkGridWF 19 c1_g84 = true := rfl
def c1_t84 : BernTree := (.splitRad .leafNeg (.splitRad .leafNeg (.splitRad .leafNeg .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_84 : checkBernTreeFast 19 BIAS1 c1_t84 c1_g84 = true := rfl
theorem c1_neg_84 : GridNeg 19 BIAS1 c1_g84 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t84 c1_g84 (checkGridWF_sound 19 c1_g84 c1_wf_84) c1_ok_84

theorem c1_wf_100 : checkGridWF 19 c1_g100 = true := rfl
def c1_t100 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_100 : checkBernTreeFast 19 BIAS1 c1_t100 c1_g100 = true := rfl
theorem c1_neg_100 : GridNeg 19 BIAS1 c1_g100 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t100 c1_g100 (checkGridWF_sound 19 c1_g100 c1_wf_100) c1_ok_100

theorem c1_wf_116 : checkGridWF 19 c1_g116 = true := rfl
def c1_t116 : BernTree := (.rot (.rot (.splitE0 (.splitRad (.splitRad .leafNeg .leafNeg) .leafNeg) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_116 : checkBernTreeFast 19 BIAS1 c1_t116 c1_g116 = true := rfl
theorem c1_neg_116 : GridNeg 19 BIAS1 c1_g116 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t116 c1_g116 (checkGridWF_sound 19 c1_g116 c1_wf_116) c1_ok_116

theorem c1_wf_132 : checkGridWF 19 c1_g132 = true := rfl
def c1_t132 : BernTree := (.rot (.splitE0 (.splitRad .leafNeg (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg)) (.splitRad (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_132 : checkBernTreeFast 19 BIAS1 c1_t132 c1_g132 = true := rfl
theorem c1_neg_132 : GridNeg 19 BIAS1 c1_g132 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t132 c1_g132 (checkGridWF_sound 19 c1_g132 c1_wf_132) c1_ok_132

theorem c1_wf_148 : checkGridWF 19 c1_g148 = true := rfl
def c1_t148 : BernTree := (.splitRad .leafNeg (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.splitRad .leafNeg .leafNeg)))))) (.splitRad .leafNeg .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_148 : checkBernTreeFast 19 BIAS1 c1_t148 c1_g148 = true := rfl
theorem c1_neg_148 : GridNeg 19 BIAS1 c1_g148 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t148 c1_g148 (checkGridWF_sound 19 c1_g148 c1_wf_148) c1_ok_148

theorem c1_wf_164 : checkGridWF 19 c1_g164 = true := rfl
theorem c1_r1_164 : rotGridNat 19 c1_g164 = c1_g164_r1 := rfl
theorem c1_wf_164_r1 : checkGridWF 19 c1_g164_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_164 : angSplitGridFast c1_g164_r1 = (c1_g162, c1_g163) := rfl

theorem c1_wf_180 : checkGridWF 19 c1_g180 = true := rfl
def c1_t180 : BernTree := (.splitRad .leafNeg (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_180 : checkBernTreeFast 19 BIAS1 c1_t180 c1_g180 = true := rfl
theorem c1_neg_180 : GridNeg 19 BIAS1 c1_g180 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t180 c1_g180 (checkGridWF_sound 19 c1_g180 c1_wf_180) c1_ok_180

theorem c1_wf_196 : checkGridWF 19 c1_g196 = true := rfl
def c1_t196 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_196 : checkBernTreeFast 19 BIAS1 c1_t196 c1_g196 = true := rfl
theorem c1_neg_196 : GridNeg 19 BIAS1 c1_g196 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t196 c1_g196 (checkGridWF_sound 19 c1_g196 c1_wf_196) c1_ok_196

theorem c1_wf_212 : checkGridWF 19 c1_g212 = true := rfl
theorem c1_r1_212 : rotGridNat 19 c1_g212 = c1_g212_r1 := rfl
theorem c1_r2_212 : rotGridNat 19 c1_g212_r1 = c1_g212_r2 := rfl
theorem c1_wf_212_r2 : checkGridWF 19 c1_g212_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_212 : angSplitGridFast c1_g212_r2 = (c1_g184, c1_g211) := rfl

theorem c1_wf_228 : checkGridWF 19 c1_g228 = true := rfl
def c1_t228 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_228 : checkBernTreeFast 19 BIAS1 c1_t228 c1_g228 = true := rfl
theorem c1_neg_228 : GridNeg 19 BIAS1 c1_g228 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t228 c1_g228 (checkGridWF_sound 19 c1_g228 c1_wf_228) c1_ok_228

theorem c1_wf_244 : checkGridWF 19 c1_g244 = true := rfl
def c1_t244 : BernTree := (.splitRad .leafNeg (.splitRad (.splitRad (.splitRad .leafNeg .leafNeg) .leafNeg) .leafNeg))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_244 : checkBernTreeFast 19 BIAS1 c1_t244 c1_g244 = true := rfl
theorem c1_neg_244 : GridNeg 19 BIAS1 c1_g244 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t244 c1_g244 (checkGridWF_sound 19 c1_g244 c1_wf_244) c1_ok_244

theorem c1_wf_260 : checkGridWF 19 c1_g260 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_260 : radSplitGridNat c1_g260 = (c1_g248, c1_g259) := rfl

theorem c1_wf_276 : checkGridWF 19 c1_g276 = true := rfl
theorem c1_r1_276 : rotGridNat 19 c1_g276 = c1_g276_r1 := rfl
theorem c1_r2_276 : rotGridNat 19 c1_g276_r1 = c1_g276_r2 := rfl
theorem c1_wf_276_r2 : checkGridWF 19 c1_g276_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_276 : angSplitGridFast c1_g276_r2 = (c1_g270, c1_g275) := rfl

theorem c1_wf_292 : checkGridWF 19 c1_g292 = true := rfl
theorem c1_r1_292 : rotGridNat 19 c1_g292 = c1_g292_r1 := rfl
theorem c1_r2_292 : rotGridNat 19 c1_g292_r1 = c1_g292_r2 := rfl
theorem c1_wf_292_r2 : checkGridWF 19 c1_g292_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_292 : angSplitGridFast c1_g292_r2 = (c1_g176, c1_g291) := rfl

end Tet
