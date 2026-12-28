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
public import Tet.CertExt1Grids25

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_3 : checkGridWF 19 c1_g3 = true := rfl
theorem c1_r1_3 : rotGridNat 19 c1_g3 = c1_g3_r1 := rfl
theorem c1_wf_3_r1 : checkGridWF 19 c1_g3_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_3 : angSplitGridFast c1_g3_r1 = (c1_g1, c1_g2) := rfl

theorem c1_wf_19 : checkGridWF 19 c1_g19 = true := rfl
def c1_t19 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_19 : checkBernTreeFast 19 BIAS1 c1_t19 c1_g19 = true := rfl
theorem c1_neg_19 : GridNeg 19 BIAS1 c1_g19 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t19 c1_g19 (checkGridWF_sound 19 c1_g19 c1_wf_19) c1_ok_19

theorem c1_wf_35 : checkGridWF 19 c1_g35 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_35 : radSplitGridNat c1_g35 = (c1_g21, c1_g34) := rfl

theorem c1_wf_51 : checkGridWF 19 c1_g51 = true := rfl
theorem c1_r1_51 : rotGridNat 19 c1_g51 = c1_g51_r1 := rfl
theorem c1_r2_51 : rotGridNat 19 c1_g51_r1 = c1_g51_r2 := rfl
theorem c1_wf_51_r2 : checkGridWF 19 c1_g51_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_51 : angSplitGridFast c1_g51_r2 = (c1_g37, c1_g50) := rfl

theorem c1_wf_67 : checkGridWF 19 c1_g67 = true := rfl
theorem c1_r1_67 : rotGridNat 19 c1_g67 = c1_g67_r1 := rfl
theorem c1_r2_67 : rotGridNat 19 c1_g67_r1 = c1_g67_r2 := rfl
theorem c1_wf_67_r2 : checkGridWF 19 c1_g67_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_67 : angSplitGridFast c1_g67_r2 = (c1_g53, c1_g66) := rfl

theorem c1_wf_83 : checkGridWF 19 c1_g83 = true := rfl
def c1_t83 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_83 : checkBernTreeFast 19 BIAS1 c1_t83 c1_g83 = true := rfl
theorem c1_neg_83 : GridNeg 19 BIAS1 c1_g83 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t83 c1_g83 (checkGridWF_sound 19 c1_g83 c1_wf_83) c1_ok_83

theorem c1_wf_99 : checkGridWF 19 c1_g99 = true := rfl
def c1_t99 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_99 : checkBernTreeFast 19 BIAS1 c1_t99 c1_g99 = true := rfl
theorem c1_neg_99 : GridNeg 19 BIAS1 c1_g99 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t99 c1_g99 (checkGridWF_sound 19 c1_g99 c1_wf_99) c1_ok_99

theorem c1_wf_115 : checkGridWF 19 c1_g115 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_115 : radSplitGridNat c1_g115 = (c1_g113, c1_g114) := rfl

theorem c1_wf_131 : checkGridWF 19 c1_g131 = true := rfl
def c1_t131 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_131 : checkBernTreeFast 19 BIAS1 c1_t131 c1_g131 = true := rfl
theorem c1_neg_131 : GridNeg 19 BIAS1 c1_g131 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t131 c1_g131 (checkGridWF_sound 19 c1_g131 c1_wf_131) c1_ok_131

theorem c1_wf_147 : checkGridWF 19 c1_g147 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_147 : radSplitGridNat c1_g147 = (c1_g145, c1_g146) := rfl

theorem c1_wf_163 : checkGridWF 19 c1_g163 = true := rfl
def c1_t163 : BernTree := .leafNeg
set_option maxHeartbeats 8000000 in
private theorem c1_ok_163 : checkBernTreeFast 19 BIAS1 c1_t163 c1_g163 = true := rfl
theorem c1_neg_163 : GridNeg 19 BIAS1 c1_g163 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t163 c1_g163 (checkGridWF_sound 19 c1_g163 c1_wf_163) c1_ok_163

theorem c1_wf_179 : checkGridWF 19 c1_g179 = true := rfl
theorem c1_r1_179 : rotGridNat 19 c1_g179 = c1_g179_r1 := rfl
theorem c1_r2_179 : rotGridNat 19 c1_g179_r1 = c1_g179_r2 := rfl
theorem c1_wf_179_r2 : checkGridWF 19 c1_g179_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_179 : angSplitGridFast c1_g179_r2 = (c1_g177, c1_g178) := rfl

theorem c1_wf_195 : checkGridWF 19 c1_g195 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_195 : radSplitGridNat c1_g195 = (c1_g187, c1_g194) := rfl

theorem c1_wf_211 : checkGridWF 19 c1_g211 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_211 : angSplitGridFast c1_g211 = (c1_g205, c1_g210) := rfl

theorem c1_wf_227 : checkGridWF 19 c1_g227 = true := rfl
theorem c1_r1_227 : rotGridNat 19 c1_g227 = c1_g227_r1 := rfl
theorem c1_r2_227 : rotGridNat 19 c1_g227_r1 = c1_g227_r2 := rfl
theorem c1_wf_227_r2 : checkGridWF 19 c1_g227_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_227 : angSplitGridFast c1_g227_r2 = (c1_g221, c1_g226) := rfl

theorem c1_wf_243 : checkGridWF 19 c1_g243 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_243 : radSplitGridNat c1_g243 = (c1_g227, c1_g242) := rfl

theorem c1_wf_259 : checkGridWF 19 c1_g259 = true := rfl
theorem c1_r1_259 : rotGridNat 19 c1_g259 = c1_g259_r1 := rfl
theorem c1_r2_259 : rotGridNat 19 c1_g259_r1 = c1_g259_r2 := rfl
theorem c1_wf_259_r2 : checkGridWF 19 c1_g259_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_259 : angSplitGridFast c1_g259_r2 = (c1_g249, c1_g258) := rfl

theorem c1_wf_275 : checkGridWF 19 c1_g275 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_275 : angSplitGridFast c1_g275 = (c1_g271, c1_g274) := rfl

theorem c1_wf_291 : checkGridWF 19 c1_g291 = true := rfl
theorem c1_r1_291 : rotGridNat 19 c1_g291 = c1_g291_r1 := rfl
theorem c1_r2_291 : rotGridNat 19 c1_g291_r1 = c1_g291_r2 := rfl
theorem c1_wf_291_r2 : checkGridWF 19 c1_g291_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_291 : angSplitGridFast c1_g291_r2 = (c1_g243, c1_g290) := rfl

end Tet
