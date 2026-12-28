/-
Copyright (c) 2026 Anders Houlberg (original D = 15 framework).
Adapted and generated for degree D = 19 (2D = 38) by Felix Kamieth (2026).
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Tet.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Tet.PackingBound
import Tet.PolyIdentities
import Tet.CertExt1
import Tet.CertExt2

/-!
# Tet.Main

Assembles the full zero-`sorry`, zero-`native_decide`, zero-floating-point proof of
an upper bound on the 3D translative packing density of the regular tetrahedron:
- `Tet.upper_bound : deltaT ≤ 367354766 / 1000000000`
- `Tet.tet_beats_prior_records` (strictly improving Ye 2026 `0.367376227845`,
  Kamieth v1 2026 `0.367384240`, Coleman 2026 `0.367393107`, Tir 2026 `0.367419733`,
  Houlberg 2026 Palomar `0.367565074`, Alexander Pütz 2016 `0.368333384`,
  and Dostert et al. *DCG* 2017 `0.374568355`).
-/

@[expose] public section

namespace Tet

open scoped ENNReal

/-- Sorting three nonnegative reals into `y0 ≥ y1 ≥ y2 ≥ 0` preserves `P_monom_scaled`, `max`, and sum. -/
private lemma sort_nonneg_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ y0 y1 y2 : ℝ,
      0 ≤ y2 ∧ y2 ≤ y1 ∧ y1 ≤ y0 ∧
      P_monom_scaled a b c = P_monom_scaled y0 y1 y2 ∧
      y0 = max a (max b c) ∧
      y0 + y1 + y2 = a + b + c := by
  by_cases hab : b ≤ a
  · by_cases hbc : c ≤ b
    · refine ⟨a, b, c, hc, hbc, hab, rfl, ?_, rfl⟩
      rw [max_eq_left hbc, max_eq_left hab]
    · have hcb : b ≤ c := le_of_not_ge hbc
      by_cases hac : c ≤ a
      · refine ⟨a, c, b, hb, hcb, hac, (P_monom_scaled_swap12 a b c).symm, ?_, by ring⟩
        rw [max_eq_right hcb, max_eq_left hac]
      · have hca : a ≤ c := le_of_not_ge hac
        refine ⟨c, a, b, hb, hab, hca, ?_, ?_, by ring⟩
        · rw [← P_monom_scaled_swap12 a b c, ← P_monom_scaled_swap01 a c b]
        · rw [max_eq_right hcb, max_eq_right hca]
  · have hba : a ≤ b := le_of_not_ge hab
    by_cases hac : c ≤ a
    · refine ⟨b, a, c, hc, hac, hba, (P_monom_scaled_swap01 a b c).symm, ?_, by ring⟩
      rw [max_eq_left (le_trans hac hba), max_eq_right hba]
    · have hca : a ≤ c := le_of_not_ge hac
      by_cases hbc : c ≤ b
      · refine ⟨b, c, a, ha, hca, hbc, ?_, ?_, by ring⟩
        · rw [← P_monom_scaled_swap01 a b c, ← P_monom_scaled_swap12 b a c]
        · rw [max_eq_left hbc, max_eq_right hba]
      · have hcb : b ≤ c := le_of_not_ge hbc
        refine ⟨c, b, a, ha, hba, hcb, ?_, ?_, by ring⟩
        · rw [← P_monom_scaled_swap01 a b c, ← P_monom_scaled_swap12 b a c, ← P_monom_scaled_swap01 b c a]
        · rw [max_eq_right hcb, max_eq_right (le_trans hba hcb)]

/-- Global exterior nonpositivity of the witness function `evalHerm3D witnessTerms`. -/
private theorem witness_exterior_nonpos (x : Fin 3 → ℝ)
    (hext : 16 / 9 ≤ |Real.sqrt Real.pi * x 0| ∨
            16 / 9 ≤ |Real.sqrt Real.pi * x 1| ∨
            16 / 9 ≤ |Real.sqrt Real.pi * x 2| ∨
            32 / 9 ≤ |Real.sqrt Real.pi * x 0| + |Real.sqrt Real.pi * x 1| + |Real.sqrt Real.pi * x 2|) :
    evalHerm3D witnessTerms x ≤ 0 := by
  rw [evalHerm3D_witness_eq, P_herm_scaled_eq_P_monom_scaled]
  have hPneg : P_monom_scaled (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1) (Real.sqrt Real.pi * x 2) < 0 := by
    rw [← P_monom_scaled_abs]
    rcases sort_nonneg_three |Real.sqrt Real.pi * x 0| |Real.sqrt Real.pi * x 1| |Real.sqrt Real.pi * x 2|
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) with ⟨y0, y1, y2, hy2, hy12, hy01, hPeq, hmax, hsum⟩
    rw [hPeq]
    by_cases hcut : (16 : ℝ) / 9 ≤ y0
    · exact chart1_neg hy2 hy12 hy01 hcut
    · have hbelow : y0 < (16 : ℝ) / 9 := lt_of_not_ge hcut
      have hge_sum : (32 : ℝ) / 9 ≤ y0 + y1 + y2 := by
        rw [hsum]
        rcases hext with h0 | h1 | h2 | hs
        · exfalso; have : |Real.sqrt Real.pi * x 0| ≤ y0 := by rw [hmax]; exact le_max_left _ _
          linarith
        · exfalso; have : |Real.sqrt Real.pi * x 1| ≤ y0 := by rw [hmax]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        · exfalso; have : |Real.sqrt Real.pi * x 2| ≤ y0 := by rw [hmax]; exact le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        · exact hs
      exact chart2_neg hy2 hy12 hy01 hbelow hge_sum
  have hS : (0 : ℝ) < (SCALE_Q : ℝ) := by unfold SCALE_Q; positivity
  have hexp : 0 ≤ Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := le_of_lt (Real.exp_pos _)
  have hdiv : P_monom_scaled (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1) (Real.sqrt Real.pi * x 2) / (SCALE_Q : ℝ) ≤ 0 :=
    le_of_lt (div_neg_of_neg_of_pos hPneg hS)
  exact mul_nonpos_of_nonpos_of_nonneg hdiv hexp

/-- Strict lower bound `1392081999207926961 / 250000000000000000 < π * √π` via Mathlib's `Real.pi_gt_d20`. -/
private lemma pi_mul_sqrt_pi_gt :
    (1392081999207926961 : ℝ) / 250000000000000000 < Real.pi * Real.sqrt Real.pi := by
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hsq_rhs : (Real.pi * Real.sqrt Real.pi) ^ 2 = Real.pi ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hpi_pos)]; ring
  have hcube : (3.14159265358979323846 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  have hnum : ((1392081999207926961 : ℝ) / 250000000000000000) ^ 2 < (3.14159265358979323846 : ℝ) ^ 3 := by
    norm_num
  have hsq_lt : ((1392081999207926961 : ℝ) / 250000000000000000) ^ 2 < (Real.pi * Real.sqrt Real.pi) ^ 2 := by
    linarith
  have hrhs_nn : 0 ≤ Real.pi * Real.sqrt Real.pi := by positivity
  nlinarith

/-- Main upper bound `δ_T(T) ≤ 367354766 / 1000000000`. -/
theorem upper_bound_proof : deltaT ≤ (367354766 : ℝ≥0∞) / 1000000000 := by
  have hf0 : evalHerm3D witnessTerms 0 = (10816553916347403913835243613 : ℝ) / 9903520314283042199192993792 :=
    evalHerm3D_witness_zero
  have hg0 : evalHerm3DHat witnessTerms 0 = (20282409603651619574741739318949 : ℝ) / 20282409603651670423947251286016 :=
    evalHerm3DHat_witness_zero
  have hmain := deltaT_le_of_witness witnessTerms
    evalHerm3DHat_witness_nonneg
    (by rw [hg0]; norm_num)
    (by rw [hf0]; norm_num)
    witness_exterior_nonpos
  have hscalar :
      (4096 / 2187 : ℝ) / (Real.pi * Real.sqrt Real.pi) *
        (evalHerm3D witnessTerms 0 / evalHerm3DHat witnessTerms 0) ≤
      (367354766 : ℝ) / 1000000000 := by
    rw [hf0, hg0]
    have hpi32 := pi_mul_sqrt_pi_gt
    have hdiv_le : (4096 / 2187 : ℝ) / (Real.pi * Real.sqrt Real.pi) ≤
        (4096 / 2187 : ℝ) / ((1392081999207926961 : ℝ) / 250000000000000000) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi32)
    have hrat_pos : (0 : ℝ) ≤
        ((10816553916347403913835243613 : ℝ) / 9903520314283042199192993792) /
        ((20282409603651619574741739318949 : ℝ) / 20282409603651670423947251286016) := by norm_num
    have h1 := mul_le_mul_of_nonneg_right hdiv_le hrat_pos
    have h2 : (4096 / 2187 : ℝ) / ((1392081999207926961 : ℝ) / 250000000000000000) *
        (((10816553916347403913835243613 : ℝ) / 9903520314283042199192993792) /
          ((20282409603651619574741739318949 : ℝ) / 20282409603651670423947251286016)) ≤
        (367354766 : ℝ) / 1000000000 := by norm_num
    linarith
  have hof : ENNReal.ofReal ((367354766 : ℝ) / 1000000000) = (367354766 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  calc deltaT
      ≤ ENNReal.ofReal ((4096 / 2187 : ℝ) / (Real.pi * Real.sqrt Real.pi) *
          (evalHerm3D witnessTerms 0 / evalHerm3DHat witnessTerms 0)) := hmain
    _ ≤ ENNReal.ofReal ((367354766 : ℝ) / 1000000000) := ENNReal.ofReal_le_ofReal hscalar
    _ = (367354766 : ℝ≥0∞) / 1000000000 := hof

/-- Combined upper bound strictly improving Ye (2026), Kamieth v1 (2026), Coleman (2026),
    Tir (2026), Houlberg (2026), Pütz (2016), and Dostert et al. (2017). -/
theorem tet_beats_prior_records_proof :
    deltaT ≤ (367354766 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367376227845 : ℝ≥0∞) / 1000000000000 ∧
    deltaT < (367384240 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367393107 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367419733 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (367565074 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (368333384 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (374568355 : ℝ≥0∞) / 1000000000 := by
  have hb := upper_bound_proof
  have hYe : (367354766 : ℝ≥0∞) / 1000000000 < (367376227845 : ℝ≥0∞) / 1000000000000 := by
    have h1 : (367354766 : ℝ≥0∞) / 1000000000 = ENNReal.ofReal ((367354766 : ℝ) / 1000000000) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h2 : (367376227845 : ℝ≥0∞) / 1000000000000 = ENNReal.ofReal ((367376227845 : ℝ) / 1000000000000) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h1, h2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hK1 : (367354766 : ℝ≥0∞) / 1000000000 < (367384240 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)]; norm_num
  have hCol : (367354766 : ℝ≥0∞) / 1000000000 < (367393107 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)]; norm_num
  have h0 : (367354766 : ℝ≥0∞) / 1000000000 < (367419733 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)]; norm_num
  have h1 : (367354766 : ℝ≥0∞) / 1000000000 < (367565074 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)]; norm_num
  have h2 : (367354766 : ℝ≥0∞) / 1000000000 < (368333384 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)]; norm_num
  have h3 : (367354766 : ℝ≥0∞) / 1000000000 < (374568355 : ℝ≥0∞) / 1000000000 := by
    rw [ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)]; norm_num
  exact ⟨hb, lt_of_le_of_lt hb hYe, lt_of_le_of_lt hb hK1, lt_of_le_of_lt hb hCol,
    lt_of_le_of_lt hb h0, lt_of_le_of_lt hb h1, lt_of_le_of_lt hb h2, lt_of_le_of_lt hb h3⟩

end Tet
