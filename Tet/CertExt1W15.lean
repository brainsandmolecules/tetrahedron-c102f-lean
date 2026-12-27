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
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_14 : checkGridWF 19 c1_g14 = true := rfl
theorem c1_r1_14 : rotGridNat 19 c1_g14 = c1_g14_r1 := rfl
theorem c1_r2_14 : rotGridNat 19 c1_g14_r1 = c1_g14_r2 := rfl
theorem c1_wf_14_r2 : checkGridWF 19 c1_g14_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_14 : angSplitGridFast c1_g14_r2 = (c1_g6, c1_g13) := rfl

theorem c1_wf_30 : checkGridWF 19 c1_g30 = true := rfl
theorem c1_r1_30 : rotGridNat 19 c1_g30 = c1_g30_r1 := rfl
theorem c1_wf_30_r1 : checkGridWF 19 c1_g30_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_30 : angSplitGridFast c1_g30_r1 = (c1_g28, c1_g29) := rfl

theorem c1_wf_46 : checkGridWF 19 c1_g46 = true := rfl
def c1_t46 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_46 : checkBernTreeFast 19 BIAS1 c1_t46 c1_g46 = true := rfl
theorem c1_neg_46 : GridNeg 19 BIAS1 c1_g46 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t46 c1_g46 (checkGridWF_sound 19 c1_g46 c1_wf_46) c1_ok_46

theorem c1_wf_62 : checkGridWF 19 c1_g62 = true := rfl
theorem c1_r1_62 : rotGridNat 19 c1_g62 = c1_g62_r1 := rfl
theorem c1_r2_62 : rotGridNat 19 c1_g62_r1 = c1_g62_r2 := rfl
theorem c1_wf_62_r2 : checkGridWF 19 c1_g62_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_62 : angSplitGridFast c1_g62_r2 = (c1_g44, c1_g61) := rfl

theorem c1_wf_78 : checkGridWF 19 c1_g78 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_78 : radSplitGridNat c1_g78 = (c1_g68, c1_g77) := rfl

theorem c1_wf_94 : checkGridWF 19 c1_g94 = true := rfl
def c1_t94 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_94 : checkBernTreeFast 19 BIAS1 c1_t94 c1_g94 = true := rfl
theorem c1_neg_94 : GridNeg 19 BIAS1 c1_g94 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t94 c1_g94 (checkGridWF_sound 19 c1_g94 c1_wf_94) c1_ok_94

theorem c1_wf_110 : checkGridWF 19 c1_g110 = true := rfl
def c1_t110 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_110 : checkBernTreeFast 19 BIAS1 c1_t110 c1_g110 = true := rfl
theorem c1_neg_110 : GridNeg 19 BIAS1 c1_g110 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t110 c1_g110 (checkGridWF_sound 19 c1_g110 c1_wf_110) c1_ok_110

theorem c1_wf_126 : checkGridWF 19 c1_g126 = true := rfl
theorem c1_r1_126 : rotGridNat 19 c1_g126 = c1_g126_r1 := rfl
theorem c1_wf_126_r1 : checkGridWF 19 c1_g126_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_126 : angSplitGridFast c1_g126_r1 = (c1_g124, c1_g125) := rfl

theorem c1_wf_142 : checkGridWF 19 c1_g142 = true := rfl
def c1_t142 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_142 : checkBernTreeFast 19 BIAS1 c1_t142 c1_g142 = true := rfl
theorem c1_neg_142 : GridNeg 19 BIAS1 c1_g142 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t142 c1_g142 (checkGridWF_sound 19 c1_g142 c1_wf_142) c1_ok_142

theorem c1_wf_158 : checkGridWF 19 c1_g158 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_158 : angSplitGridFast c1_g158 = (c1_g156, c1_g157) := rfl

theorem c1_wf_174 : checkGridWF 19 c1_g174 = true := rfl
theorem c1_r1_174 : rotGridNat 19 c1_g174 = c1_g174_r1 := rfl
theorem c1_r2_174 : rotGridNat 19 c1_g174_r1 = c1_g174_r2 := rfl
theorem c1_wf_174_r2 : checkGridWF 19 c1_g174_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_174 : angSplitGridFast c1_g174_r2 = (c1_g164, c1_g173) := rfl

theorem c1_wf_190 : checkGridWF 19 c1_g190 = true := rfl
def c1_t190 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_190 : checkBernTreeFast 19 BIAS1 c1_t190 c1_g190 = true := rfl
theorem c1_neg_190 : GridNeg 19 BIAS1 c1_g190 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t190 c1_g190 (checkGridWF_sound 19 c1_g190 c1_wf_190) c1_ok_190

theorem c1_wf_206 : checkGridWF 19 c1_g206 = true := rfl
theorem c1_r1_206 : rotGridNat 19 c1_g206 = c1_g206_r1 := rfl
theorem c1_r2_206 : rotGridNat 19 c1_g206_r1 = c1_g206_r2 := rfl
theorem c1_wf_206_r2 : checkGridWF 19 c1_g206_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_206 : angSplitGridFast c1_g206_r2 = (c1_g204, c1_g205) := rfl

theorem c1_wf_222 : checkGridWF 19 c1_g222 = true := rfl
def c1_t222 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_222 : checkBernTreeFast 19 BIAS1 c1_t222 c1_g222 = true := rfl
theorem c1_neg_222 : GridNeg 19 BIAS1 c1_g222 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t222 c1_g222 (checkGridWF_sound 19 c1_g222 c1_wf_222) c1_ok_222

theorem c1_wf_238 : checkGridWF 19 c1_g238 = true := rfl
def c1_t238 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_238 : checkBernTreeFast 19 BIAS1 c1_t238 c1_g238 = true := rfl
theorem c1_neg_238 : GridNeg 19 BIAS1 c1_g238 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t238 c1_g238 (checkGridWF_sound 19 c1_g238 c1_wf_238) c1_ok_238

theorem c1_wf_254 : checkGridWF 19 c1_g254 = true := rfl
def c1_t254 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_254 : checkBernTreeFast 19 BIAS1 c1_t254 c1_g254 = true := rfl
theorem c1_neg_254 : GridNeg 19 BIAS1 c1_g254 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t254 c1_g254 (checkGridWF_sound 19 c1_g254 c1_wf_254) c1_ok_254

theorem c1_wf_270 : checkGridWF 19 c1_g270 = true := rfl
theorem c1_r1_270 : rotGridNat 19 c1_g270 = c1_g270_r1 := rfl
theorem c1_wf_270_r1 : checkGridWF 19 c1_g270_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_270 : angSplitGridFast c1_g270_r1 = (c1_g268, c1_g269) := rfl

theorem c1_wf_286 : checkGridWF 19 c1_g286 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_286 : radSplitGridNat c1_g286 = (c1_g284, c1_g285) := rfl

theorem c1_wf_302 : checkGridWF 19 c1_g302 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_302 : angSplitGridFast c1_g302 = (c1_g300, c1_g301) := rfl

theorem c1_wf_318 : checkGridWF 19 c1_g318 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_318 : radSplitGridNat c1_g318 = (c1_g316, c1_g317) := rfl

theorem c1_wf_334 : checkGridWF 19 c1_g334 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_334 : radSplitGridNat c1_g334 = (c1_g330, c1_g333) := rfl

theorem c1_wf_350 : checkGridWF 19 c1_g350 = true := rfl
theorem c1_r1_350 : rotGridNat 19 c1_g350 = c1_g350_r1 := rfl
theorem c1_wf_350_r1 : checkGridWF 19 c1_g350_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_350 : angSplitGridFast c1_g350_r1 = (c1_g342, c1_g349) := rfl

theorem c1_wf_366 : checkGridWF 19 c1_g366 = true := rfl
def c1_t366 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_366 : checkBernTreeFast 19 BIAS1 c1_t366 c1_g366 = true := rfl
theorem c1_neg_366 : GridNeg 19 BIAS1 c1_g366 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t366 c1_g366 (checkGridWF_sound 19 c1_g366 c1_wf_366) c1_ok_366

theorem c1_wf_382 : checkGridWF 19 c1_g382 = true := rfl
theorem c1_r1_382 : rotGridNat 19 c1_g382 = c1_g382_r1 := rfl
theorem c1_r2_382 : rotGridNat 19 c1_g382_r1 = c1_g382_r2 := rfl
theorem c1_wf_382_r2 : checkGridWF 19 c1_g382_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_382 : angSplitGridFast c1_g382_r2 = (c1_g352, c1_g381) := rfl

theorem c1_wf_398 : checkGridWF 19 c1_g398 = true := rfl
theorem c1_r1_398 : rotGridNat 19 c1_g398 = c1_g398_r1 := rfl
theorem c1_r2_398 : rotGridNat 19 c1_g398_r1 = c1_g398_r2 := rfl
theorem c1_wf_398_r2 : checkGridWF 19 c1_g398_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_398 : angSplitGridFast c1_g398_r2 = (c1_g394, c1_g397) := rfl

theorem c1_wf_414 : checkGridWF 19 c1_g414 = true := rfl
theorem c1_r1_414 : rotGridNat 19 c1_g414 = c1_g414_r1 := rfl
theorem c1_wf_414_r1 : checkGridWF 19 c1_g414_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_414 : angSplitGridFast c1_g414_r1 = (c1_g382, c1_g413) := rfl

theorem c1_wf_430 : checkGridWF 19 c1_g430 = true := rfl
theorem c1_r1_430 : rotGridNat 19 c1_g430 = c1_g430_r1 := rfl
theorem c1_wf_430_r1 : checkGridWF 19 c1_g430_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_430 : angSplitGridFast c1_g430_r1 = (c1_g428, c1_g429) := rfl

end Tet
