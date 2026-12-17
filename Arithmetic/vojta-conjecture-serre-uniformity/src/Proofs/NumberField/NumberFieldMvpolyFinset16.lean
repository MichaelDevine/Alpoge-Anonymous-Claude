import Proofs.WittVector.WittNumberFieldMvpoly44
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero13
import Proofs.NumberField.NumberFieldPlacePolyLe23
import Proofs.NumberField.NumberFieldPolyFinrankLe25
import Proofs.NumberField.NumberFieldPlaceMvpolyLe24

namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField aux_sym_10058 MvPolynomial

theorem aux_lem_20223 : AuxNs1290 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  classical
  obtain ⟨m, z, hm0, -, hz⟩ := aux_lem_27738 K _ G.support fun aux_sym_1403 => G.coeff aux_sym_1403
  have h_step_8519 : 0 ≤ H := (D.AuxNs6858.aux_le_lem_1098 _).trans (hH 0)
  have hf : 1 ≤ aux_sym_7889 K := aux_le_lem_6563
  have h1 : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg δ))
  have hsum : ∑ aux_sym_1403 ∈ G.support, aux_sym_4157.ht (G.coeff aux_sym_1403) ≤ ((δ : ℝ) + 1) ^ 2 * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun aux_sym_1403 _ => hH aux_sym_1403).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast AuxNs4750.AuxNs1290.card_le_of_mvpoly_lem_14 G hδ) h_step_8519
  have aux_sym_8282 : ∀ aux_sym_1403, (∑ n ∈ G.support, monomial n (z n)).coeff aux_sym_1403 = if aux_sym_1403 ∈ G.support then z aux_sym_1403 else 0 := fun aux_sym_1403 => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine AuxNs4750.AuxNs1290.aux_sym_216 δ K i G Ω x y 1 le_rfl (H + aux_sym_7889 K - 1) (by linarith) _ ?_ m hm0
    (∑ n ∈ G.support, monomial n (z n)) (MvPolynomial.ext _ _ fun aux_sym_1403 => ?_) (fun aux_sym_1403 => ?_) hδ hgen
  · rw [Nat.cast_one, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) δ]) (by norm_num))
      (by linarith)
  · rw [coeff_map, coeff_C_mul, aux_sym_8282]
    split_ifs with h
    · exact (hz aux_sym_1403 h).1
    · rw [notMem_support_iff.1 h, map_zero, mul_zero]
  · rw [aux_sym_8282, Nat.cast_one, mul_one, sub_add_cancel]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hf)
    have h3 := mul_nonneg (zero_le_one.trans h1) h_step_8519
    split_ifs with h
    · exact (hz aux_sym_1403 h).2.trans (by linarith)
    · simp only [map_zero, D.AuxNs6858.aux_eq_zero_lem_58, zero_le_one, max_eq_left, Real.log_one]
      linarith

end aux_sym_5167.AuxNs4750.AuxNs3829
