import Proofs.Matrix.MatrixDetTrace43
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixLinearMapNormIff

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset
variable {n : ℕ} {L : MatrixSumStruct n} {y u v w : Fin n → ℝ}

theorem complex_eq_lem_309 (e : ad L ℝ u *ᵥ v = w) : ad L ℂ (aux_sym_135 u) * ad L ℂ (aux_sym_135 v) - ad L ℂ (aux_sym_135 v) * ad L ℂ (aux_sym_135 u) = ad L ℂ (aux_sym_135 w) := by
  rw [← aux_eq_lem_5927, ← e, eq_of_matrix_lem_759, complex_eq_lem_106 u]
theorem complex_eq_lem_149 (e : ad L ℝ u *ᵥ v = -w) : ad L ℂ (aux_sym_135 u) * ad L ℂ (aux_sym_135 v) - ad L ℂ (aux_sym_135 v) * ad L ℂ (aux_sym_135 u) = -ad L ℂ (aux_sym_135 w) := by
  rw [complex_eq_lem_309 e, ← aux_eq_lem_14178]; exact congrArg _ (funext fun _ => ofReal_neg _)
theorem complex_lem_340 (e : ad L ℝ u *ᵥ v = 0) : Commute (ad L ℂ (aux_sym_135 u)) (ad L ℂ (aux_sym_135 v)) := sub_eq_zero.1 ((complex_eq_lem_309 e).trans aux_eq_zero_lem_1359)
theorem trace_complex_eq_zero_lem_2 (h : y ∈ aux_sym_8060 L) (a b : Fin n → ℂ) : (ad L ℂ a * (ad L ℂ a * ad L ℂ b)).trace = 0 := by
  have i := (det_ne_zero_lem_7 (R := ℂ) h).isUnit
  have e : (ad L ℂ a * (ad L ℂ a * ad L ℂ b))ᵀ * aux_sym_9261 L ℂ = -(aux_sym_9261 L ℂ * (ad L ℂ b * ad L ℂ a * ad L ℂ a)) := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad L ℂ b)ᵀ * (ad L ℂ a)ᵀ * aux_eq_zero_lem_1453 a - (ad L ℂ b)ᵀ * aux_eq_zero_lem_1453 a * ad L ℂ a +
      aux_eq_zero_lem_1453 b * ad L ℂ a * ad L ℂ a
  have := congrArg (fun M => (M * (aux_sym_9261 L ℂ)⁻¹).trace) e
  simp only [mul_nonsing_inv_cancel_right _ _ i, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm _ (aux_sym_9261 L ℂ)⁻¹, nonsing_inv_mul_cancel_left _ _ i, mul_assoc, trace_mul_comm (ad L ℂ b), mul_assoc] at this
  exact CharZero.eq_neg_self_iff.1 this
theorem eq_of_matrix_complex_lem_185 {X Y K : Matrix (Fin n) (Fin n) ℂ} (e : Yᴴ * K = -(K * X)) : (aux_sym_7377 Y)ᴴ * K = K * aux_sym_7377 (-X) := by
  simp only [aux_sym_7377, pow_two, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, star_inv₀, star_ofNat]
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) e + (2 : ℂ)⁻¹ • (Yᴴ * e - e * X)
theorem complex_eq_lem_129 (u : Fin n → ℝ) : (ad L ℂ (aux_sym_135 u))ᴴ * aux_sym_9261 L ℂ = -(aux_sym_9261 L ℂ * ad L ℂ (aux_sym_135 u)) := by
  rw [← aux_eq_lem_351, complex_eq_lem_106]
  exact congrArg (· * _) (Matrix.ext fun _ _ => conj_ofReal _)

theorem aux_lem_29705 : Lie.AuxNs6120 := by
  rintro n L y h b - s t c ⟨f1, f2, aux_sym_2616, -⟩ B hB
  simp only [Lie.aux_sym_1028] at aux_sym_2616
  have aux_sym_4775 : ∀ a, ad L ℝ y *ᵥ ad L ℝ y *ᵥ c a = -c a := fun a => aux_iff_lem_1984.1 (aux_iff_lem_1629.1 (f2 a).2.2.1)
  have aux_sym_4629 : ∀ a b, a ≠ b → ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    rw [aux_eq_lem_10312 y, mulVec_neg, (aux_sym_2616 a b d).2, neg_zero]
  have aux_sym_4350 : ∀ a b, a ≠ b → ad L ℝ (ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    have := aux_sym_211 (L := L) y (c a) (ad L ℝ y *ᵥ c b)
    rwa [aux_sym_4629 a b d, aux_sym_4775, mulVec_neg, (aux_sym_2616 a b d).1, mulVec_zero, neg_zero, add_zero, eq_comm] at this
  have aux_sym_5653 : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ c a = -(ad L ℝ y *ᵥ c a) := fun a => by
    rw [aux_eq_lem_10312, aux_eq_lem_10312 y, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f2 a).2.2.2]
  have aux_sym_8598 : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c a = c a := fun a => by
    rw [aux_sym_211, aux_sym_5653, aux_eq_lem_10312 _ y, aux_sym_211 y (c a), aux_sym_6513, mulVec_neg, aux_sym_4775, mulVec_neg, aux_sym_6513]
    simp [aux_eq_zero_lem_1359]
  have tr : ∀ a, (ad L ℂ (aux_sym_135 y) * ad L ℂ (aux_sym_135 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace = (c a ⬝ᵥ aux_sym_9261 L ℝ *ᵥ c a : ℝ) := fun a => by
    have aux_sym_5336 := aux_eq_lem_8861 (L := L) (c a) y (ad L ℝ y *ᵥ c a)
    rw [aux_eq_lem_10312 (c a) y, neg_dotProduct, neg_inj, aux_eq_lem_8861, aux_sym_4775, mulVec_neg, dotProduct_neg, neg_neg, trace_eq_lem_82 y] at aux_sym_5336
    rw [aux_sym_5336]
    generalize ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a = k
    simp [complex_eq_lem_106, trace, mul_apply]
  have g := (aux_sym_2281.MatrixDetNs56.aux_decl_156 hB).isUnit
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := det_trace_eq_of_matrix_lem_3 (H := aux_decl_427 L (aux_sym_135 y)) (X := fun a => ad L ℂ (aux_sym_135 (c a)) - I • ad L ℂ (aux_sym_135 (ad L ℝ y *ᵥ c a)))
    (Y := fun a => ad L ℂ (aux_sym_135 (c a)) + I • ad L ℂ (aux_sym_135 (ad L ℝ y *ᵥ c a)))
    (h := fun a => (2 * I) • ad L ℂ (aux_sym_135 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))) (aux_lem_30361 h)
    ((aux_sym_2281.MatrixDetNs56.complex_lem_213 hB).symm.trans (by rw [complexDef_523, complex_eq_lem_354, aux_decl_427, complex_eq_lem_106, pow_two]; rfl))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ g])
    (fun a => aux_iff_lem_681.2 (by
      rw [aux_decl_427]
      linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        I • complex_eq_lem_309 (L := L) (u := y) (v := c a) rfl - (I * I) • complex_eq_lem_149 (aux_sym_4775 a) + I_mul_I • ad L ℂ (aux_sym_135 (c a))))
    (fun a => aux_iff_lem_681.2 (by
      rw [aux_decl_427]
      linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        -(I • complex_eq_lem_309 (L := L) (u := y) (v := c a) rfl) - (I * I) • complex_eq_lem_149 (aux_sym_4775 a) + I_mul_I • ad L ℂ (aux_sym_135 (c a))))
    (fun a => by
      constructor
      · linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • complex_eq_lem_309 (L := L) (u := c a) (v := ad L ℝ y *ᵥ c a) rfl
      · linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • complex_eq_lem_149 (aux_sym_5653 a) + (2 * I * I) • complex_eq_lem_309 (aux_sym_8598 a) + (2 * I_mul_I) • ad L ℂ (aux_sym_135 (c a)))
    fun a b d => by
      have aux_sym_1323 := complex_lem_340 (aux_sym_2616 a b d).1
      have aux_sym_1492 := (complex_lem_340 (aux_sym_4629 a b d)).smul_right I
      have aux_sym_4257 := (complex_lem_340 (aux_sym_4629 b a d.symm)).symm.smul_left I
      have aux_sym_9620 := ((complex_lem_340 (aux_sym_4350 a b d)).smul_left I).smul_right I
      exact ⟨(aux_sym_1323.sub_left aux_sym_4257).sub_right (aux_sym_1492.sub_left aux_sym_9620), (aux_sym_1323.add_left aux_sym_4257).add_right (aux_sym_1492.add_left aux_sym_9620),
        (aux_sym_1323.sub_left aux_sym_4257).add_right (aux_sym_1492.sub_left aux_sym_9620)⟩
  have aux_sym_3657 : ∀ a, c a ⬝ᵥ aux_sym_9261 L ℝ *ᵥ c a = k a := fun a => ofReal_injective (by
    rw [ofReal_natCast, ← aux_sym_5336, ← tr]
    simp only [complexDef_523, aux_decl_427, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, trace_smul, trace_sub, trace_complex_eq_zero_lem_2 h, smul_eq_mul]
    linear_combination (ad L ℂ (aux_sym_135 y) * ad L ℂ (aux_sym_135 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace * I_mul_I)
  have cs : ∀ f : Fin s → Fin n → ℝ, ∑ a, (t a : ℂ) • ad L ℂ (aux_sym_135 (f a)) = ad L ℂ (aux_sym_135 (∑ a, t a • f a)) := fun f => by
    simp only [← aux_sym_8511, ← sum_eq_of_finset_lem_161]
    exact congrArg _ (funext fun i => by simp [aux_sym_135])
  replace aux_sym_5555 := aux_sym_5555 (fun a => t a) univ
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_comm _ I, ← smul_sum, cs, ← mulVec_smul,
    ← mulVec_sum, ← f1] at aux_sym_5555
  have e : Lie.aux_sym_1440 L (Lie.aux_sym_6817 L y b) = aux_sym_7377 (ad L ℂ (aux_sym_135 b) + I • ad L ℂ (aux_sym_135 (ad L ℝ y *ᵥ b))) := by
    rw [← aux_sym_8511, ← aux_sym_5935]; rfl
  simp only [aux_sym_3657, Real.rpow_natCast]
  push_cast
  rw [e, ← aux_sym_5555, mul_comm, ← det_mul, conjTranspose_mul, Matrix.mul_assoc (of B)ᴴ (aux_sym_7377 _)ᴴ,
    eq_of_matrix_complex_lem_185 (X := ad L ℂ (aux_sym_135 b) - I • ad L ℂ (aux_sym_135 (ad L ℝ y *ᵥ b))) (by
      rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, complex_eq_lem_129, complex_eq_lem_129, mul_sub, mul_smul_comm, star_def, conj_I]
      module), Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, mul_nonsing_inv_cancel_left _ _ g]
  simp only [Matrix.mul_assoc]

end aux_sym_6671.L
