import Proofs.NumberField.NumberFieldPlaceMatrix48

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem ideal_ne_zero_of_place_lem (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem ideal_log_eq_of_place_lem_3 (T : Finset (FinitePlace F)) :
    Real.log (placeIdealFinsetDef T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold placeIdealFinsetDef
  exact Real.log_prod fun v _ => ideal_ne_zero_of_place_lem v

theorem log_le_of_place_finset_lem_3 (T : Finset (FinitePlace F)) : 0 ≤ Real.log (placeIdealFinsetDef T) := by
  rw [ideal_log_eq_of_place_lem_3]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem ideal_log_le_of_place_lem {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (placeIdealFinsetDef T) ≤ placeIdealLogDef_5 T a := by
  rw [ideal_log_eq_of_place_lem_3, ← Finset.sum_sub_distrib]
  unfold placeIdealLogDef_5
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem aux_lem_19491 : auxDef_10088 := by
  intro aux_sym_10419 h_step_6656 N q d t u hN F _ _ hd B hB T h_step_14247 aux_sym_5389 y hy c a J hc hw aux_sym_6589 hvol aux_sym_5952 ξ hξ h_step_32370
  simp only [auxDef_8782, auxDef_4530] at aux_sym_5952
  push_cast at aux_sym_5952
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := log_le_of_place_finset_lem_3 T
  have hB1 : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg (le_max_left _ _)
  have h_step_7459 : 0 ≤ aux_sym_4586 T B := by unfold aux_sym_4586; linarith
  have aux_sym_8602 : matrixLogDef_2 B ≤ aux_sym_4586 T B := by unfold matrixLogDef_2 aux_sym_4586; linarith
  have h_step_6216 : Real.log (placeIdealFinsetDef T) ≤ aux_sym_4586 T B := by unfold aux_sym_4586; linarith
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (aux_sym_10419 N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA h_step_7459
  have h2 := mul_le_mul_of_nonneg_left h_step_6216 (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left aux_sym_8602 hA
  have h5 := mul_le_mul_of_nonneg_left h_step_6216 (Nat.cast_nonneg (α := ℝ) (auxDef_6751 N q (2 * t + 1)))
  have aux_sym_10106 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (auxDef_6751 N q (2 * t + 1))) h_step_7459
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) h_step_7459
  have h_step_35628 : 0 ≤ J := by linarith
  have h_step_11957 : J ≤ (d : ℝ) * J := le_mul_of_one_le_left h_step_35628 aux_sym_1538
  have aux_sym_10464 : Real.log (placeIdealFinsetDef T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine h_step_6656 N q d (2 * t + 1) u hN F hd B hB T h_step_14247 aux_sym_5389 y hy c a J hc hw aux_sym_6589 ?_ (by linarith)
      (by linarith) ξ hξ h_step_32370
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := ideal_log_le_of_place_lem T a
    linarith

end aux_sym_4781.AuxNs4098.AuxNs2724
