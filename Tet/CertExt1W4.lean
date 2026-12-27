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
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids33
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids37

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_3 : checkGridWF 19 c1_g3 = true := rfl
def c1_t3 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_3 : checkBernTreeFast 19 BIAS1 c1_t3 c1_g3 = true := rfl
theorem c1_neg_3 : GridNeg 19 BIAS1 c1_g3 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t3 c1_g3 (checkGridWF_sound 19 c1_g3 c1_wf_3) c1_ok_3

theorem c1_wf_19 : checkGridWF 19 c1_g19 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_19 : angSplitGridFast c1_g19 = (c1_g5, c1_g18) := rfl

theorem c1_wf_35 : checkGridWF 19 c1_g35 = true := rfl
def c1_t35 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_35 : checkBernTreeFast 19 BIAS1 c1_t35 c1_g35 = true := rfl
theorem c1_neg_35 : GridNeg 19 BIAS1 c1_g35 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t35 c1_g35 (checkGridWF_sound 19 c1_g35 c1_wf_35) c1_ok_35

theorem c1_wf_51 : checkGridWF 19 c1_g51 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_51 : angSplitGridFast c1_g51 = (c1_g49, c1_g50) := rfl

theorem c1_wf_67 : checkGridWF 19 c1_g67 = true := rfl
theorem c1_r1_67 : rotGridNat 19 c1_g67 = c1_g67_r1 := rfl
theorem c1_r2_67 : rotGridNat 19 c1_g67_r1 = c1_g67_r2 := rfl
theorem c1_wf_67_r2 : checkGridWF 19 c1_g67_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_67 : angSplitGridFast c1_g67_r2 = (c1_g33, c1_g66) := rfl

theorem c1_wf_83 : checkGridWF 19 c1_g83 = true := rfl
theorem c1_r1_83 : rotGridNat 19 c1_g83 = c1_g83_r1 := rfl
theorem c1_r2_83 : rotGridNat 19 c1_g83_r1 = c1_g83_r2 := rfl
theorem c1_wf_83_r2 : checkGridWF 19 c1_g83_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_83 : angSplitGridFast c1_g83_r2 = (c1_g79, c1_g82) := rfl

theorem c1_wf_99 : checkGridWF 19 c1_g99 = true := rfl
def c1_t99 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_99 : checkBernTreeFast 19 BIAS1 c1_t99 c1_g99 = true := rfl
theorem c1_neg_99 : GridNeg 19 BIAS1 c1_g99 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t99 c1_g99 (checkGridWF_sound 19 c1_g99 c1_wf_99) c1_ok_99

theorem c1_wf_115 : checkGridWF 19 c1_g115 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_115 : angSplitGridFast c1_g115 = (c1_g111, c1_g114) := rfl

theorem c1_wf_131 : checkGridWF 19 c1_g131 = true := rfl
def c1_t131 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_131 : checkBernTreeFast 19 BIAS1 c1_t131 c1_g131 = true := rfl
theorem c1_neg_131 : GridNeg 19 BIAS1 c1_g131 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t131 c1_g131 (checkGridWF_sound 19 c1_g131 c1_wf_131) c1_ok_131

theorem c1_wf_147 : checkGridWF 19 c1_g147 = true := rfl
def c1_t147 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_147 : checkBernTreeFast 19 BIAS1 c1_t147 c1_g147 = true := rfl
theorem c1_neg_147 : GridNeg 19 BIAS1 c1_g147 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t147 c1_g147 (checkGridWF_sound 19 c1_g147 c1_wf_147) c1_ok_147

theorem c1_wf_163 : checkGridWF 19 c1_g163 = true := rfl
theorem c1_r1_163 : rotGridNat 19 c1_g163 = c1_g163_r1 := rfl
theorem c1_wf_163_r1 : checkGridWF 19 c1_g163_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_163 : angSplitGridFast c1_g163_r1 = (c1_g149, c1_g162) := rfl

theorem c1_wf_179 : checkGridWF 19 c1_g179 = true := rfl
theorem c1_r1_179 : rotGridNat 19 c1_g179 = c1_g179_r1 := rfl
theorem c1_wf_179_r1 : checkGridWF 19 c1_g179_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_179 : angSplitGridFast c1_g179_r1 = (c1_g175, c1_g178) := rfl

theorem c1_wf_195 : checkGridWF 19 c1_g195 = true := rfl
def c1_t195 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_195 : checkBernTreeFast 19 BIAS1 c1_t195 c1_g195 = true := rfl
theorem c1_neg_195 : GridNeg 19 BIAS1 c1_g195 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t195 c1_g195 (checkGridWF_sound 19 c1_g195 c1_wf_195) c1_ok_195

theorem c1_wf_211 : checkGridWF 19 c1_g211 = true := rfl
theorem c1_r1_211 : rotGridNat 19 c1_g211 = c1_g211_r1 := rfl
theorem c1_r2_211 : rotGridNat 19 c1_g211_r1 = c1_g211_r2 := rfl
theorem c1_wf_211_r2 : checkGridWF 19 c1_g211_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_211 : angSplitGridFast c1_g211_r2 = (c1_g207, c1_g210) := rfl

theorem c1_wf_227 : checkGridWF 19 c1_g227 = true := rfl
def c1_t227 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_227 : checkBernTreeFast 19 BIAS1 c1_t227 c1_g227 = true := rfl
theorem c1_neg_227 : GridNeg 19 BIAS1 c1_g227 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t227 c1_g227 (checkGridWF_sound 19 c1_g227 c1_wf_227) c1_ok_227

theorem c1_wf_243 : checkGridWF 19 c1_g243 = true := rfl
def c1_t243 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_243 : checkBernTreeFast 19 BIAS1 c1_t243 c1_g243 = true := rfl
theorem c1_neg_243 : GridNeg 19 BIAS1 c1_g243 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t243 c1_g243 (checkGridWF_sound 19 c1_g243 c1_wf_243) c1_ok_243

theorem c1_wf_259 : checkGridWF 19 c1_g259 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_259 : radSplitGridNat c1_g259 = (c1_g255, c1_g258) := rfl

theorem c1_wf_275 : checkGridWF 19 c1_g275 = true := rfl
def c1_t275 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_275 : checkBernTreeFast 19 BIAS1 c1_t275 c1_g275 = true := rfl
theorem c1_neg_275 : GridNeg 19 BIAS1 c1_g275 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t275 c1_g275 (checkGridWF_sound 19 c1_g275 c1_wf_275) c1_ok_275

theorem c1_wf_291 : checkGridWF 19 c1_g291 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_291 : radSplitGridNat c1_g291 = (c1_g283, c1_g290) := rfl

theorem c1_wf_307 : checkGridWF 19 c1_g307 = true := rfl
theorem c1_r1_307 : rotGridNat 19 c1_g307 = c1_g307_r1 := rfl
theorem c1_wf_307_r1 : checkGridWF 19 c1_g307_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_307 : angSplitGridFast c1_g307_r1 = (c1_g273, c1_g306) := rfl

theorem c1_wf_323 : checkGridWF 19 c1_g323 = true := rfl
theorem c1_r1_323 : rotGridNat 19 c1_g323 = c1_g323_r1 := rfl
theorem c1_wf_323_r1 : checkGridWF 19 c1_g323_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_323 : angSplitGridFast c1_g323_r1 = (c1_g321, c1_g322) := rfl

theorem c1_wf_339 : checkGridWF 19 c1_g339 = true := rfl
def c1_t339 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_339 : checkBernTreeFast 19 BIAS1 c1_t339 c1_g339 = true := rfl
theorem c1_neg_339 : GridNeg 19 BIAS1 c1_g339 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t339 c1_g339 (checkGridWF_sound 19 c1_g339 c1_wf_339) c1_ok_339

theorem c1_wf_355 : checkGridWF 19 c1_g355 = true := rfl
def c1_t355 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_355 : checkBernTreeFast 19 BIAS1 c1_t355 c1_g355 = true := rfl
theorem c1_neg_355 : GridNeg 19 BIAS1 c1_g355 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t355 c1_g355 (checkGridWF_sound 19 c1_g355 c1_wf_355) c1_ok_355

theorem c1_wf_371 : checkGridWF 19 c1_g371 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_371 : radSplitGridNat c1_g371 = (c1_g365, c1_g370) := rfl

theorem c1_wf_387 : checkGridWF 19 c1_g387 = true := rfl
def c1_t387 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_387 : checkBernTreeFast 19 BIAS1 c1_t387 c1_g387 = true := rfl
theorem c1_neg_387 : GridNeg 19 BIAS1 c1_g387 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t387 c1_g387 (checkGridWF_sound 19 c1_g387 c1_wf_387) c1_ok_387

theorem c1_wf_403 : checkGridWF 19 c1_g403 = true := rfl
def c1_t403 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_403 : checkBernTreeFast 19 BIAS1 c1_t403 c1_g403 = true := rfl
theorem c1_neg_403 : GridNeg 19 BIAS1 c1_g403 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t403 c1_g403 (checkGridWF_sound 19 c1_g403 c1_wf_403) c1_ok_403

theorem c1_wf_419 : checkGridWF 19 c1_g419 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_419 : radSplitGridNat c1_g419 = (c1_g417, c1_g418) := rfl

theorem c1_wf_435 : checkGridWF 19 c1_g435 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_435 : radSplitGridNat c1_g435 = (c1_g433, c1_g434) := rfl

end Tet
