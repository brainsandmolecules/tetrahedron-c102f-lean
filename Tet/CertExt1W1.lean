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
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_0 : checkGridWF 19 c1_g0 = true := rfl
def c1_t0 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_0 : checkBernTreeFast 19 BIAS1 c1_t0 c1_g0 = true := rfl
theorem c1_neg_0 : GridNeg 19 BIAS1 c1_g0 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t0 c1_g0 (checkGridWF_sound 19 c1_g0 c1_wf_0) c1_ok_0

theorem c1_wf_16 : checkGridWF 19 c1_g16 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_16 : angSplitGridFast c1_g16 = (c1_g14, c1_g15) := rfl

theorem c1_wf_32 : checkGridWF 19 c1_g32 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_32 : radSplitGridNat c1_g32 = (c1_g24, c1_g31) := rfl

theorem c1_wf_48 : checkGridWF 19 c1_g48 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_48 : angSplitGridFast c1_g48 = (c1_g46, c1_g47) := rfl

theorem c1_wf_64 : checkGridWF 19 c1_g64 = true := rfl
theorem c1_r1_64 : rotGridNat 19 c1_g64 = c1_g64_r1 := rfl
theorem c1_wf_64_r1 : checkGridWF 19 c1_g64_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_64 : angSplitGridFast c1_g64_r1 = (c1_g62, c1_g63) := rfl

theorem c1_wf_80 : checkGridWF 19 c1_g80 = true := rfl
def c1_t80 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_80 : checkBernTreeFast 19 BIAS1 c1_t80 c1_g80 = true := rfl
theorem c1_neg_80 : GridNeg 19 BIAS1 c1_g80 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t80 c1_g80 (checkGridWF_sound 19 c1_g80 c1_wf_80) c1_ok_80

theorem c1_wf_96 : checkGridWF 19 c1_g96 = true := rfl
def c1_t96 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_96 : checkBernTreeFast 19 BIAS1 c1_t96 c1_g96 = true := rfl
theorem c1_neg_96 : GridNeg 19 BIAS1 c1_g96 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t96 c1_g96 (checkGridWF_sound 19 c1_g96 c1_wf_96) c1_ok_96

theorem c1_wf_112 : checkGridWF 19 c1_g112 = true := rfl
def c1_t112 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_112 : checkBernTreeFast 19 BIAS1 c1_t112 c1_g112 = true := rfl
theorem c1_neg_112 : GridNeg 19 BIAS1 c1_g112 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t112 c1_g112 (checkGridWF_sound 19 c1_g112 c1_wf_112) c1_ok_112

theorem c1_wf_128 : checkGridWF 19 c1_g128 = true := rfl
def c1_t128 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_128 : checkBernTreeFast 19 BIAS1 c1_t128 c1_g128 = true := rfl
theorem c1_neg_128 : GridNeg 19 BIAS1 c1_g128 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t128 c1_g128 (checkGridWF_sound 19 c1_g128 c1_wf_128) c1_ok_128

theorem c1_wf_144 : checkGridWF 19 c1_g144 = true := rfl
def c1_t144 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_144 : checkBernTreeFast 19 BIAS1 c1_t144 c1_g144 = true := rfl
theorem c1_neg_144 : GridNeg 19 BIAS1 c1_g144 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t144 c1_g144 (checkGridWF_sound 19 c1_g144 c1_wf_144) c1_ok_144

theorem c1_wf_160 : checkGridWF 19 c1_g160 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_160 : angSplitGridFast c1_g160 = (c1_g158, c1_g159) := rfl

theorem c1_wf_176 : checkGridWF 19 c1_g176 = true := rfl
def c1_t176 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_176 : checkBernTreeFast 19 BIAS1 c1_t176 c1_g176 = true := rfl
theorem c1_neg_176 : GridNeg 19 BIAS1 c1_g176 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t176 c1_g176 (checkGridWF_sound 19 c1_g176 c1_wf_176) c1_ok_176

theorem c1_wf_192 : checkGridWF 19 c1_g192 = true := rfl
def c1_t192 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_192 : checkBernTreeFast 19 BIAS1 c1_t192 c1_g192 = true := rfl
theorem c1_neg_192 : GridNeg 19 BIAS1 c1_g192 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t192 c1_g192 (checkGridWF_sound 19 c1_g192 c1_wf_192) c1_ok_192

theorem c1_wf_208 : checkGridWF 19 c1_g208 = true := rfl
def c1_t208 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_208 : checkBernTreeFast 19 BIAS1 c1_t208 c1_g208 = true := rfl
theorem c1_neg_208 : GridNeg 19 BIAS1 c1_g208 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t208 c1_g208 (checkGridWF_sound 19 c1_g208 c1_wf_208) c1_ok_208

theorem c1_wf_224 : checkGridWF 19 c1_g224 = true := rfl
theorem c1_r1_224 : rotGridNat 19 c1_g224 = c1_g224_r1 := rfl
theorem c1_wf_224_r1 : checkGridWF 19 c1_g224_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_224 : angSplitGridFast c1_g224_r1 = (c1_g218, c1_g223) := rfl

theorem c1_wf_240 : checkGridWF 19 c1_g240 = true := rfl
def c1_t240 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_240 : checkBernTreeFast 19 BIAS1 c1_t240 c1_g240 = true := rfl
theorem c1_neg_240 : GridNeg 19 BIAS1 c1_g240 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t240 c1_g240 (checkGridWF_sound 19 c1_g240 c1_wf_240) c1_ok_240

theorem c1_wf_256 : checkGridWF 19 c1_g256 = true := rfl
def c1_t256 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_256 : checkBernTreeFast 19 BIAS1 c1_t256 c1_g256 = true := rfl
theorem c1_neg_256 : GridNeg 19 BIAS1 c1_g256 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t256 c1_g256 (checkGridWF_sound 19 c1_g256 c1_wf_256) c1_ok_256

theorem c1_wf_272 : checkGridWF 19 c1_g272 = true := rfl
theorem c1_r1_272 : rotGridNat 19 c1_g272 = c1_g272_r1 := rfl
theorem c1_r2_272 : rotGridNat 19 c1_g272_r1 = c1_g272_r2 := rfl
theorem c1_wf_272_r2 : checkGridWF 19 c1_g272_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_272 : angSplitGridFast c1_g272_r2 = (c1_g226, c1_g271) := rfl

theorem c1_wf_288 : checkGridWF 19 c1_g288 = true := rfl
theorem c1_r1_288 : rotGridNat 19 c1_g288 = c1_g288_r1 := rfl
theorem c1_r2_288 : rotGridNat 19 c1_g288_r1 = c1_g288_r2 := rfl
theorem c1_wf_288_r2 : checkGridWF 19 c1_g288_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_288 : angSplitGridFast c1_g288_r2 = (c1_g286, c1_g287) := rfl

theorem c1_wf_304 : checkGridWF 19 c1_g304 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_304 : radSplitGridNat c1_g304 = (c1_g282, c1_g303) := rfl

theorem c1_wf_320 : checkGridWF 19 c1_g320 = true := rfl
theorem c1_r1_320 : rotGridNat 19 c1_g320 = c1_g320_r1 := rfl
theorem c1_wf_320_r1 : checkGridWF 19 c1_g320_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_320 : angSplitGridFast c1_g320_r1 = (c1_g318, c1_g319) := rfl

theorem c1_wf_336 : checkGridWF 19 c1_g336 = true := rfl
def c1_t336 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_336 : checkBernTreeFast 19 BIAS1 c1_t336 c1_g336 = true := rfl
theorem c1_neg_336 : GridNeg 19 BIAS1 c1_g336 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t336 c1_g336 (checkGridWF_sound 19 c1_g336 c1_wf_336) c1_ok_336

theorem c1_wf_352 : checkGridWF 19 c1_g352 = true := rfl
theorem c1_r1_352 : rotGridNat 19 c1_g352 = c1_g352_r1 := rfl
theorem c1_r2_352 : rotGridNat 19 c1_g352_r1 = c1_g352_r2 := rfl
theorem c1_wf_352_r2 : checkGridWF 19 c1_g352_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_352 : angSplitGridFast c1_g352_r2 = (c1_g334, c1_g351) := rfl

theorem c1_wf_368 : checkGridWF 19 c1_g368 = true := rfl
theorem c1_r1_368 : rotGridNat 19 c1_g368 = c1_g368_r1 := rfl
theorem c1_r2_368 : rotGridNat 19 c1_g368_r1 = c1_g368_r2 := rfl
theorem c1_wf_368_r2 : checkGridWF 19 c1_g368_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_368 : angSplitGridFast c1_g368_r2 = (c1_g366, c1_g367) := rfl

theorem c1_wf_384 : checkGridWF 19 c1_g384 = true := rfl
def c1_t384 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_384 : checkBernTreeFast 19 BIAS1 c1_t384 c1_g384 = true := rfl
theorem c1_neg_384 : GridNeg 19 BIAS1 c1_g384 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t384 c1_g384 (checkGridWF_sound 19 c1_g384 c1_wf_384) c1_ok_384

theorem c1_wf_400 : checkGridWF 19 c1_g400 = true := rfl
def c1_t400 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_400 : checkBernTreeFast 19 BIAS1 c1_t400 c1_g400 = true := rfl
theorem c1_neg_400 : GridNeg 19 BIAS1 c1_g400 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t400 c1_g400 (checkGridWF_sound 19 c1_g400 c1_wf_400) c1_ok_400

theorem c1_wf_416 : checkGridWF 19 c1_g416 = true := rfl
def c1_t416 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_416 : checkBernTreeFast 19 BIAS1 c1_t416 c1_g416 = true := rfl
theorem c1_neg_416 : GridNeg 19 BIAS1 c1_g416 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t416 c1_g416 (checkGridWF_sound 19 c1_g416 c1_wf_416) c1_ok_416

theorem c1_wf_432 : checkGridWF 19 c1_g432 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_432 : radSplitGridNat c1_g432 = (c1_g430, c1_g431) := rfl

end Tet
