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

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_0 : checkGridWF 19 c1_g0 = true := rfl
def c1_t0 : BernTree := (.splitRad .leafNeg (.rot (.rot (.splitE0 (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg))))) .leafNeg) (.rot (.splitE0 .leafNeg .leafNeg))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_0 : checkBernTreeFast 19 BIAS1 c1_t0 c1_g0 = true := rfl
theorem c1_neg_0 : GridNeg 19 BIAS1 c1_g0 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t0 c1_g0 (checkGridWF_sound 19 c1_g0 c1_wf_0) c1_ok_0

theorem c1_wf_16 : checkGridWF 19 c1_g16 = true := rfl
def c1_t16 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_16 : checkBernTreeFast 19 BIAS1 c1_t16 c1_g16 = true := rfl
theorem c1_neg_16 : GridNeg 19 BIAS1 c1_g16 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t16 c1_g16 (checkGridWF_sound 19 c1_g16 c1_wf_16) c1_ok_16

theorem c1_wf_32 : checkGridWF 19 c1_g32 = true := rfl
theorem c1_r1_32 : rotGridNat 19 c1_g32 = c1_g32_r1 := rfl
theorem c1_wf_32_r1 : checkGridWF 19 c1_g32_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_32 : angSplitGridFast c1_g32_r1 = (c1_g30, c1_g31) := rfl

theorem c1_wf_48 : checkGridWF 19 c1_g48 = true := rfl
theorem c1_r1_48 : rotGridNat 19 c1_g48 = c1_g48_r1 := rfl
theorem c1_wf_48_r1 : checkGridWF 19 c1_g48_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_48 : angSplitGridFast c1_g48_r1 = (c1_g46, c1_g47) := rfl

theorem c1_wf_64 : checkGridWF 19 c1_g64 = true := rfl
theorem c1_r1_64 : rotGridNat 19 c1_g64 = c1_g64_r1 := rfl
theorem c1_r2_64 : rotGridNat 19 c1_g64_r1 = c1_g64_r2 := rfl
theorem c1_wf_64_r2 : checkGridWF 19 c1_g64_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_64 : angSplitGridFast c1_g64_r2 = (c1_g54, c1_g63) := rfl

theorem c1_wf_80 : checkGridWF 19 c1_g80 = true := rfl
def c1_t80 : BernTree := (.splitRad (.splitRad .leafNeg .leafNeg) .leafNeg)
set_option maxHeartbeats 8000000 in
private theorem c1_ok_80 : checkBernTreeFast 19 BIAS1 c1_t80 c1_g80 = true := rfl
theorem c1_neg_80 : GridNeg 19 BIAS1 c1_g80 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t80 c1_g80 (checkGridWF_sound 19 c1_g80 c1_wf_80) c1_ok_80

theorem c1_wf_96 : checkGridWF 19 c1_g96 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_96 : angSplitGridFast c1_g96 = (c1_g82, c1_g95) := rfl

theorem c1_wf_112 : checkGridWF 19 c1_g112 = true := rfl
def c1_t112 : BernTree := (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_112 : checkBernTreeFast 19 BIAS1 c1_t112 c1_g112 = true := rfl
theorem c1_neg_112 : GridNeg 19 BIAS1 c1_g112 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t112 c1_g112 (checkGridWF_sound 19 c1_g112 c1_wf_112) c1_ok_112

theorem c1_wf_128 : checkGridWF 19 c1_g128 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_128 : radSplitGridNat c1_g128 = (c1_g118, c1_g127) := rfl

theorem c1_wf_144 : checkGridWF 19 c1_g144 = true := rfl
def c1_t144 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_144 : checkBernTreeFast 19 BIAS1 c1_t144 c1_g144 = true := rfl
theorem c1_neg_144 : GridNeg 19 BIAS1 c1_g144 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t144 c1_g144 (checkGridWF_sound 19 c1_g144 c1_wf_144) c1_ok_144

theorem c1_wf_160 : checkGridWF 19 c1_g160 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_160 : radSplitGridNat c1_g160 = (c1_g158, c1_g159) := rfl

theorem c1_wf_176 : checkGridWF 19 c1_g176 = true := rfl
theorem c1_r1_176 : rotGridNat 19 c1_g176 = c1_g176_r1 := rfl
theorem c1_r2_176 : rotGridNat 19 c1_g176_r1 = c1_g176_r2 := rfl
theorem c1_wf_176_r2 : checkGridWF 19 c1_g176_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_176 : angSplitGridFast c1_g176_r2 = (c1_g174, c1_g175) := rfl

theorem c1_wf_192 : checkGridWF 19 c1_g192 = true := rfl
theorem c1_r1_192 : rotGridNat 19 c1_g192 = c1_g192_r1 := rfl
theorem c1_r2_192 : rotGridNat 19 c1_g192_r1 = c1_g192_r2 := rfl
theorem c1_wf_192_r2 : checkGridWF 19 c1_g192_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_192 : angSplitGridFast c1_g192_r2 = (c1_g190, c1_g191) := rfl

theorem c1_wf_208 : checkGridWF 19 c1_g208 = true := rfl
def c1_t208 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_208 : checkBernTreeFast 19 BIAS1 c1_t208 c1_g208 = true := rfl
theorem c1_neg_208 : GridNeg 19 BIAS1 c1_g208 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t208 c1_g208 (checkGridWF_sound 19 c1_g208 c1_wf_208) c1_ok_208

theorem c1_wf_224 : checkGridWF 19 c1_g224 = true := rfl
theorem c1_r1_224 : rotGridNat 19 c1_g224 = c1_g224_r1 := rfl
theorem c1_wf_224_r1 : checkGridWF 19 c1_g224_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_224 : angSplitGridFast c1_g224_r1 = (c1_g222, c1_g223) := rfl

theorem c1_wf_240 : checkGridWF 19 c1_g240 = true := rfl
def c1_t240 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_240 : checkBernTreeFast 19 BIAS1 c1_t240 c1_g240 = true := rfl
theorem c1_neg_240 : GridNeg 19 BIAS1 c1_g240 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t240 c1_g240 (checkGridWF_sound 19 c1_g240 c1_wf_240) c1_ok_240

theorem c1_wf_256 : checkGridWF 19 c1_g256 = true := rfl
theorem c1_r1_256 : rotGridNat 19 c1_g256 = c1_g256_r1 := rfl
theorem c1_r2_256 : rotGridNat 19 c1_g256_r1 = c1_g256_r2 := rfl
theorem c1_wf_256_r2 : checkGridWF 19 c1_g256_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_256 : angSplitGridFast c1_g256_r2 = (c1_g250, c1_g255) := rfl

theorem c1_wf_272 : checkGridWF 19 c1_g272 = true := rfl
def c1_t272 : BernTree := (.splitRad .leafNeg (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg)))))))
set_option maxHeartbeats 8000000 in
private theorem c1_ok_272 : checkBernTreeFast 19 BIAS1 c1_t272 c1_g272 = true := rfl
theorem c1_neg_272 : GridNeg 19 BIAS1 c1_g272 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t272 c1_g272 (checkGridWF_sound 19 c1_g272 c1_wf_272) c1_ok_272

theorem c1_wf_288 : checkGridWF 19 c1_g288 = true := rfl
theorem c1_r1_288 : rotGridNat 19 c1_g288 = c1_g288_r1 := rfl
theorem c1_wf_288_r1 : checkGridWF 19 c1_g288_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_288 : angSplitGridFast c1_g288_r1 = (c1_g286, c1_g287) := rfl

end Tet
