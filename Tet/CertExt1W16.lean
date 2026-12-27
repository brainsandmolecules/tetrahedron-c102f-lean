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
public import Tet.CertExt1Grids9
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
public import Tet.CertExt1Grids25
public import Tet.CertExt1Grids26
public import Tet.CertExt1Grids27
public import Tet.CertExt1Grids28
public import Tet.CertExt1Grids29
public import Tet.CertExt1Grids30
public import Tet.CertExt1Grids31
public import Tet.CertExt1Grids32
public import Tet.CertExt1Grids34
public import Tet.CertExt1Grids35
public import Tet.CertExt1Grids36

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_15 : checkGridWF 19 c1_g15 = true := rfl
def c1_t15 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_15 : checkBernTreeFast 19 BIAS1 c1_t15 c1_g15 = true := rfl
theorem c1_neg_15 : GridNeg 19 BIAS1 c1_g15 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t15 c1_g15 (checkGridWF_sound 19 c1_g15 c1_wf_15) c1_ok_15

theorem c1_wf_31 : checkGridWF 19 c1_g31 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_31 : angSplitGridFast c1_g31 = (c1_g27, c1_g30) := rfl

theorem c1_wf_47 : checkGridWF 19 c1_g47 = true := rfl
def c1_t47 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_47 : checkBernTreeFast 19 BIAS1 c1_t47 c1_g47 = true := rfl
theorem c1_neg_47 : GridNeg 19 BIAS1 c1_g47 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t47 c1_g47 (checkGridWF_sound 19 c1_g47 c1_wf_47) c1_ok_47

theorem c1_wf_63 : checkGridWF 19 c1_g63 = true := rfl
def c1_t63 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_63 : checkBernTreeFast 19 BIAS1 c1_t63 c1_g63 = true := rfl
theorem c1_neg_63 : GridNeg 19 BIAS1 c1_g63 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t63 c1_g63 (checkGridWF_sound 19 c1_g63 c1_wf_63) c1_ok_63

theorem c1_wf_79 : checkGridWF 19 c1_g79 = true := rfl
def c1_t79 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_79 : checkBernTreeFast 19 BIAS1 c1_t79 c1_g79 = true := rfl
theorem c1_neg_79 : GridNeg 19 BIAS1 c1_g79 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t79 c1_g79 (checkGridWF_sound 19 c1_g79 c1_wf_79) c1_ok_79

theorem c1_wf_95 : checkGridWF 19 c1_g95 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_95 : angSplitGridFast c1_g95 = (c1_g93, c1_g94) := rfl

theorem c1_wf_111 : checkGridWF 19 c1_g111 = true := rfl
def c1_t111 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_111 : checkBernTreeFast 19 BIAS1 c1_t111 c1_g111 = true := rfl
theorem c1_neg_111 : GridNeg 19 BIAS1 c1_g111 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t111 c1_g111 (checkGridWF_sound 19 c1_g111 c1_wf_111) c1_ok_111

theorem c1_wf_127 : checkGridWF 19 c1_g127 = true := rfl
theorem c1_r1_127 : rotGridNat 19 c1_g127 = c1_g127_r1 := rfl
theorem c1_r2_127 : rotGridNat 19 c1_g127_r1 = c1_g127_r2 := rfl
theorem c1_wf_127_r2 : checkGridWF 19 c1_g127_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_127 : angSplitGridFast c1_g127_r2 = (c1_g107, c1_g126) := rfl

theorem c1_wf_143 : checkGridWF 19 c1_g143 = true := rfl
theorem c1_r1_143 : rotGridNat 19 c1_g143 = c1_g143_r1 := rfl
theorem c1_r2_143 : rotGridNat 19 c1_g143_r1 = c1_g143_r2 := rfl
theorem c1_wf_143_r2 : checkGridWF 19 c1_g143_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_143 : angSplitGridFast c1_g143_r2 = (c1_g141, c1_g142) := rfl

theorem c1_wf_159 : checkGridWF 19 c1_g159 = true := rfl
def c1_t159 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_159 : checkBernTreeFast 19 BIAS1 c1_t159 c1_g159 = true := rfl
theorem c1_neg_159 : GridNeg 19 BIAS1 c1_g159 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t159 c1_g159 (checkGridWF_sound 19 c1_g159 c1_wf_159) c1_ok_159

theorem c1_wf_175 : checkGridWF 19 c1_g175 = true := rfl
def c1_t175 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_175 : checkBernTreeFast 19 BIAS1 c1_t175 c1_g175 = true := rfl
theorem c1_neg_175 : GridNeg 19 BIAS1 c1_g175 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t175 c1_g175 (checkGridWF_sound 19 c1_g175 c1_wf_175) c1_ok_175

theorem c1_wf_191 : checkGridWF 19 c1_g191 = true := rfl
theorem c1_r1_191 : rotGridNat 19 c1_g191 = c1_g191_r1 := rfl
theorem c1_r2_191 : rotGridNat 19 c1_g191_r1 = c1_g191_r2 := rfl
theorem c1_wf_191_r2 : checkGridWF 19 c1_g191_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_191 : angSplitGridFast c1_g191_r2 = (c1_g189, c1_g190) := rfl

theorem c1_wf_207 : checkGridWF 19 c1_g207 = true := rfl
def c1_t207 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_207 : checkBernTreeFast 19 BIAS1 c1_t207 c1_g207 = true := rfl
theorem c1_neg_207 : GridNeg 19 BIAS1 c1_g207 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t207 c1_g207 (checkGridWF_sound 19 c1_g207 c1_wf_207) c1_ok_207

theorem c1_wf_223 : checkGridWF 19 c1_g223 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_223 : radSplitGridNat c1_g223 = (c1_g221, c1_g222) := rfl

theorem c1_wf_239 : checkGridWF 19 c1_g239 = true := rfl
theorem c1_r1_239 : rotGridNat 19 c1_g239 = c1_g239_r1 := rfl
theorem c1_r2_239 : rotGridNat 19 c1_g239_r1 = c1_g239_r2 := rfl
theorem c1_wf_239_r2 : checkGridWF 19 c1_g239_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_239 : angSplitGridFast c1_g239_r2 = (c1_g237, c1_g238) := rfl

theorem c1_wf_255 : checkGridWF 19 c1_g255 = true := rfl
def c1_t255 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_255 : checkBernTreeFast 19 BIAS1 c1_t255 c1_g255 = true := rfl
theorem c1_neg_255 : GridNeg 19 BIAS1 c1_g255 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t255 c1_g255 (checkGridWF_sound 19 c1_g255 c1_wf_255) c1_ok_255

theorem c1_wf_271 : checkGridWF 19 c1_g271 = true := rfl
theorem c1_r1_271 : rotGridNat 19 c1_g271 = c1_g271_r1 := rfl
theorem c1_wf_271_r1 : checkGridWF 19 c1_g271_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_271 : angSplitGridFast c1_g271_r1 = (c1_g227, c1_g270) := rfl

theorem c1_wf_287 : checkGridWF 19 c1_g287 = true := rfl
def c1_t287 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_287 : checkBernTreeFast 19 BIAS1 c1_t287 c1_g287 = true := rfl
theorem c1_neg_287 : GridNeg 19 BIAS1 c1_g287 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t287 c1_g287 (checkGridWF_sound 19 c1_g287 c1_wf_287) c1_ok_287

theorem c1_wf_303 : checkGridWF 19 c1_g303 = true := rfl
theorem c1_r1_303 : rotGridNat 19 c1_g303 = c1_g303_r1 := rfl
theorem c1_wf_303_r1 : checkGridWF 19 c1_g303_r1 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_303 : angSplitGridFast c1_g303_r1 = (c1_g293, c1_g302) := rfl

theorem c1_wf_319 : checkGridWF 19 c1_g319 = true := rfl
def c1_t319 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_319 : checkBernTreeFast 19 BIAS1 c1_t319 c1_g319 = true := rfl
theorem c1_neg_319 : GridNeg 19 BIAS1 c1_g319 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t319 c1_g319 (checkGridWF_sound 19 c1_g319 c1_wf_319) c1_ok_319

theorem c1_wf_335 : checkGridWF 19 c1_g335 = true := rfl
def c1_t335 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_335 : checkBernTreeFast 19 BIAS1 c1_t335 c1_g335 = true := rfl
theorem c1_neg_335 : GridNeg 19 BIAS1 c1_g335 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t335 c1_g335 (checkGridWF_sound 19 c1_g335 c1_wf_335) c1_ok_335

theorem c1_wf_351 : checkGridWF 19 c1_g351 = true := rfl
theorem c1_r1_351 : rotGridNat 19 c1_g351 = c1_g351_r1 := rfl
theorem c1_r2_351 : rotGridNat 19 c1_g351_r1 = c1_g351_r2 := rfl
theorem c1_wf_351_r2 : checkGridWF 19 c1_g351_r2 = true := rfl
set_option maxHeartbeats 2000000 in
theorem c1_sp_351 : angSplitGridFast c1_g351_r2 = (c1_g341, c1_g350) := rfl

theorem c1_wf_367 : checkGridWF 19 c1_g367 = true := rfl
def c1_t367 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 2000000 in
private theorem c1_ok_367 : checkBernTreeFast 19 BIAS1 c1_t367 c1_g367 = true := rfl
theorem c1_neg_367 : GridNeg 19 BIAS1 c1_g367 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t367 c1_g367 (checkGridWF_sound 19 c1_g367 c1_wf_367) c1_ok_367

theorem c1_wf_383 : checkGridWF 19 c1_g383 = true := rfl
def c1_t383 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_383 : checkBernTreeFast 19 BIAS1 c1_t383 c1_g383 = true := rfl
theorem c1_neg_383 : GridNeg 19 BIAS1 c1_g383 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t383 c1_g383 (checkGridWF_sound 19 c1_g383 c1_wf_383) c1_ok_383

theorem c1_wf_399 : checkGridWF 19 c1_g399 = true := rfl
def c1_t399 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 2000000 in
private theorem c1_ok_399 : checkBernTreeFast 19 BIAS1 c1_t399 c1_g399 = true := rfl
theorem c1_neg_399 : GridNeg 19 BIAS1 c1_g399 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t399 c1_g399 (checkGridWF_sound 19 c1_g399 c1_wf_399) c1_ok_399

theorem c1_wf_415 : checkGridWF 19 c1_g415 = true := rfl
def c1_t415 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_415 : checkBernTreeFast 19 BIAS1 c1_t415 c1_g415 = true := rfl
theorem c1_neg_415 : GridNeg 19 BIAS1 c1_g415 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t415 c1_g415 (checkGridWF_sound 19 c1_g415 c1_wf_415) c1_ok_415

theorem c1_wf_431 : checkGridWF 19 c1_g431 = true := rfl
def c1_t431 : BernTree := .leafNeg
set_option maxHeartbeats 2000000 in
private theorem c1_ok_431 : checkBernTreeFast 19 BIAS1 c1_t431 c1_g431 = true := rfl
theorem c1_neg_431 : GridNeg 19 BIAS1 c1_g431 :=
  checkBernTreeFast_sound 19 BIAS1 c1_t431 c1_g431 (checkGridWF_sound 19 c1_g431 c1_wf_431) c1_ok_431

end Tet
