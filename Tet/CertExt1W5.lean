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
public import Tet.CertExt1Grids24
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids36
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_4 : checkGridWF 19 c1_g4 = true := rfl
theorem c1_r1_4 : rotGridNat 19 c1_g4 = c1_g4_r1 := rfl
theorem c1_r2_4 : rotGridNat 19 c1_g4_r1 = c1_g4_r2 := rfl
theorem c1_wf_4_r2 : checkGridWF 19 c1_g4_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_4 : angSplitGridFast c1_g4_r2 = (c1_g2, c1_g3) := rfl

theorem c1_wf_20 : checkGridWF 19 c1_g20 = true := rfl
theorem c1_r1_20 : rotGridNat 19 c1_g20 = c1_g20_r1 := rfl
theorem c1_r2_20 : rotGridNat 19 c1_g20_r1 = c1_g20_r2 := rfl
theorem c1_wf_20_r2 : checkGridWF 19 c1_g20_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_20 : angSplitGridFast c1_g20_r2 = (c1_g4, c1_g19) := rfl

theorem c1_wf_36 : checkGridWF 19 c1_g36 = true := rfl
theorem c1_r1_36 : rotGridNat 19 c1_g36 = c1_g36_r1 := rfl
theorem c1_wf_36_r1 : checkGridWF 19 c1_g36_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_36 : angSplitGridFast c1_g36_r1 = (c1_g34, c1_g35) := rfl

theorem c1_wf_52 : checkGridWF 19 c1_g52 = true := rfl
def c1_t52 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_52 : checkBernTreeFast 19 BIAS1 c1_t52 c1_g52 = true := rfl
theorem c1_neg_52 : GridNeg 19 BIAS1 c1_g52 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t52 c1_g52 (checkGridWF_sound 19 c1_g52 c1_wf_52) c1_ok_52

theorem c1_wf_68 : checkGridWF 19 c1_g68 = true := rfl
def c1_t68 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_68 : checkBernTreeFast 19 BIAS1 c1_t68 c1_g68 = true := rfl
theorem c1_neg_68 : GridNeg 19 BIAS1 c1_g68 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t68 c1_g68 (checkGridWF_sound 19 c1_g68 c1_wf_68) c1_ok_68

theorem c1_wf_84 : checkGridWF 19 c1_g84 = true := rfl
def c1_t84 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_84 : checkBernTreeFast 19 BIAS1 c1_t84 c1_g84 = true := rfl
theorem c1_neg_84 : GridNeg 19 BIAS1 c1_g84 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t84 c1_g84 (checkGridWF_sound 19 c1_g84 c1_wf_84) c1_ok_84

theorem c1_wf_100 : checkGridWF 19 c1_g100 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_100 : radSplitGridNat c1_g100 = (c1_g98, c1_g99) := rfl

theorem c1_wf_116 : checkGridWF 19 c1_g116 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_116 : radSplitGridNat c1_g116 = (c1_g110, c1_g115) := rfl

theorem c1_wf_132 : checkGridWF 19 c1_g132 = true := rfl
def c1_t132 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_132 : checkBernTreeFast 19 BIAS1 c1_t132 c1_g132 = true := rfl
theorem c1_neg_132 : GridNeg 19 BIAS1 c1_g132 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t132 c1_g132 (checkGridWF_sound 19 c1_g132 c1_wf_132) c1_ok_132

theorem c1_wf_148 : checkGridWF 19 c1_g148 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_148 : radSplitGridNat c1_g148 = (c1_g146, c1_g147) := rfl

theorem c1_wf_164 : checkGridWF 19 c1_g164 = true := rfl
theorem c1_r1_164 : rotGridNat 19 c1_g164 = c1_g164_r1 := rfl
theorem c1_r2_164 : rotGridNat 19 c1_g164_r1 = c1_g164_r2 := rfl
theorem c1_wf_164_r2 : checkGridWF 19 c1_g164_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_164 : angSplitGridFast c1_g164_r2 = (c1_g148, c1_g163) := rfl

theorem c1_wf_180 : checkGridWF 19 c1_g180 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_180 : angSplitGridFast c1_g180 = (c1_g174, c1_g179) := rfl

theorem c1_wf_196 : checkGridWF 19 c1_g196 = true := rfl
def c1_t196 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_196 : checkBernTreeFast 19 BIAS1 c1_t196 c1_g196 = true := rfl
theorem c1_neg_196 : GridNeg 19 BIAS1 c1_g196 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t196 c1_g196 (checkGridWF_sound 19 c1_g196 c1_wf_196) c1_ok_196

theorem c1_wf_212 : checkGridWF 19 c1_g212 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_212 : radSplitGridNat c1_g212 = (c1_g206, c1_g211) := rfl

theorem c1_wf_228 : checkGridWF 19 c1_g228 = true := rfl
def c1_t228 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_228 : checkBernTreeFast 19 BIAS1 c1_t228 c1_g228 = true := rfl
theorem c1_neg_228 : GridNeg 19 BIAS1 c1_g228 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t228 c1_g228 (checkGridWF_sound 19 c1_g228 c1_wf_228) c1_ok_228

theorem c1_wf_244 : checkGridWF 19 c1_g244 = true := rfl
def c1_t244 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_244 : checkBernTreeFast 19 BIAS1 c1_t244 c1_g244 = true := rfl
theorem c1_neg_244 : GridNeg 19 BIAS1 c1_g244 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t244 c1_g244 (checkGridWF_sound 19 c1_g244 c1_wf_244) c1_ok_244

theorem c1_wf_260 : checkGridWF 19 c1_g260 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_260 : radSplitGridNat c1_g260 = (c1_g254, c1_g259) := rfl

theorem c1_wf_276 : checkGridWF 19 c1_g276 = true := rfl
def c1_t276 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_276 : checkBernTreeFast 19 BIAS1 c1_t276 c1_g276 = true := rfl
theorem c1_neg_276 : GridNeg 19 BIAS1 c1_g276 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t276 c1_g276 (checkGridWF_sound 19 c1_g276 c1_wf_276) c1_ok_276

theorem c1_wf_292 : checkGridWF 19 c1_g292 = true := rfl
def c1_t292 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_292 : checkBernTreeFast 19 BIAS1 c1_t292 c1_g292 = true := rfl
theorem c1_neg_292 : GridNeg 19 BIAS1 c1_g292 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t292 c1_g292 (checkGridWF_sound 19 c1_g292 c1_wf_292) c1_ok_292

theorem c1_wf_308 : checkGridWF 19 c1_g308 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_308 : radSplitGridNat c1_g308 = (c1_g194, c1_g307) := rfl

theorem c1_wf_324 : checkGridWF 19 c1_g324 = true := rfl
def c1_t324 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_324 : checkBernTreeFast 19 BIAS1 c1_t324 c1_g324 = true := rfl
theorem c1_neg_324 : GridNeg 19 BIAS1 c1_g324 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t324 c1_g324 (checkGridWF_sound 19 c1_g324 c1_wf_324) c1_ok_324

theorem c1_wf_340 : checkGridWF 19 c1_g340 = true := rfl
theorem c1_r1_340 : rotGridNat 19 c1_g340 = c1_g340_r1 := rfl
theorem c1_wf_340_r1 : checkGridWF 19 c1_g340_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_340 : angSplitGridFast c1_g340_r1 = (c1_g338, c1_g339) := rfl

theorem c1_wf_356 : checkGridWF 19 c1_g356 = true := rfl
def c1_t356 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_356 : checkBernTreeFast 19 BIAS1 c1_t356 c1_g356 = true := rfl
theorem c1_neg_356 : GridNeg 19 BIAS1 c1_g356 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t356 c1_g356 (checkGridWF_sound 19 c1_g356 c1_wf_356) c1_ok_356

theorem c1_wf_372 : checkGridWF 19 c1_g372 = true := rfl
def c1_t372 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_372 : checkBernTreeFast 19 BIAS1 c1_t372 c1_g372 = true := rfl
theorem c1_neg_372 : GridNeg 19 BIAS1 c1_g372 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t372 c1_g372 (checkGridWF_sound 19 c1_g372 c1_wf_372) c1_ok_372

theorem c1_wf_388 : checkGridWF 19 c1_g388 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_388 : radSplitGridNat c1_g388 = (c1_g386, c1_g387) := rfl

theorem c1_wf_404 : checkGridWF 19 c1_g404 = true := rfl
theorem c1_r1_404 : rotGridNat 19 c1_g404 = c1_g404_r1 := rfl
theorem c1_wf_404_r1 : checkGridWF 19 c1_g404_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_404 : angSplitGridFast c1_g404_r1 = (c1_g402, c1_g403) := rfl

theorem c1_wf_420 : checkGridWF 19 c1_g420 = true := rfl
def c1_t420 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_420 : checkBernTreeFast 19 BIAS1 c1_t420 c1_g420 = true := rfl
theorem c1_neg_420 : GridNeg 19 BIAS1 c1_g420 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t420 c1_g420 (checkGridWF_sound 19 c1_g420 c1_wf_420) c1_ok_420

theorem c1_wf_436 : checkGridWF 19 c1_g436 = true := rfl
theorem c1_r1_436 : rotGridNat 19 c1_g436 = c1_g436_r1 := rfl
theorem c1_wf_436_r1 : checkGridWF 19 c1_g436_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_436 : angSplitGridFast c1_g436_r1 = (c1_g426, c1_g435) := rfl

end Tet
