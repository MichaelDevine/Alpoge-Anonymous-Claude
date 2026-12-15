import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

noncomputable section

namespace MatrixLinearNs282

theorem matrix_linear_eq_lem_2914 (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem matrix_exists_lem_22 (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => matrix_linear_eq_lem_2914 (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem matrix_linear_eq_zero_lem_250 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : MatrixLinearNs1182 θ z w = 0) :
    ArtinGaloisNs2456 θ z w = 0 := by
  unfold MatrixLinearNs1182 at h
  have hz : discrDef_18 z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : discrDef_18 w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem matrix_linear_lt_lem_276 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem matrix_linear_eq_zero_of_matrix_lem_102 (h_step_hyp_2706 : IsMatrixLinearLtPred64) (h_step_hyp_40356 : IsMatrixLinearLtPred10) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (h_step_hyp_47926 : ∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • cont_measurable_norm_eq_lem a c) (h2 : θ ![0, 0, 1] = mu • cont_measurable_norm_eq_lem a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, MatrixLinearNs1182 θ z w = 0 → IsDetMatrixLtPred g w z := by
  have val_fld_3716 := (h_step_hyp_2706 θ lam mu a c a' c' h_step_hyp_47926 hl hm h1 h2).1
  have h_prod_ne_zero_hyp_6 : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at val_fld_3716
    norm_num at val_fld_3716
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' h_prod_ne_zero_hyp_6
  obtain ⟨D, g, hD, hg⟩ := matrix_exists_lem_22 !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have h_eq_hyp_5814 := matrix_linear_eq_zero_lem_250 θ z w hz
  rw [h_step_hyp_40356 θ lam mu a c a' c' h_step_hyp_47926 hl hm h1 h2 z w] at h_eq_hyp_5814
  have h_ne_zero_hyp_908 : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have core_arithmetic_prop_lem_2620 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 h_eq_hyp_5814).resolve_left h_ne_zero_hyp_908)
  have h_ne_zero_hyp_538 : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff h_ne_zero_hyp_538).1 (sub_eq_zero.1 core_arithmetic_prop_lem_2620)
  have matrix_linear_mem_lem_2216 : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have diff_det_eq_of_matrix_lem_6 : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h_prod_ne_zero_hyp_6))))
    rw [← diff_det_eq_of_matrix_lem_6] at hpos
    exact_mod_cast hpos
  · rw [matrix_linear_mem_lem_2216, matrix_linear_mem_lem_2216, matrix_linear_mem_lem_2216, matrix_linear_mem_lem_2216]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem matrix_linear_lt_lem_436 (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem matrix_linear_lt_lem_286 (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end MatrixLinearNs282

open MatrixLinearNs282

theorem matrix_linear_eq_lem_724 (h_step_hyp_14808 : IsMatrixLinearMemPred24) (h_step_hyp_19020 : IsMatrixLinearMemPred10) (h_step_hyp_42088 : IsMatrixLinearExistsPred608) {n : ℕ} (X : ConvexMeasureNs30 n) : IsMatrixLinearExistsPred294 X := by
  intro i hi p
  obtain ⟨⟨h_mem_hyp_2934, PolynomialRingsNs244, h_le_hyp_1830, hg1, e1, he1, hx1⟩, ⟨h_step_hyp_49720, BinaryPolynomial, h_step_hyp_43854, hg2, e2, matrix_linear_eq_lem_6442, hx2⟩⟩ := h_step_hyp_42088 n X i hi
  have m1 := h_step_hyp_19020 n X h_mem_hyp_2934 PolynomialRingsNs244 h_le_hyp_1830 hg1
  have log_sum_prod_exists_lem := h_step_hyp_19020 n X h_step_hyp_49720 BinaryPolynomial h_step_hyp_43854 hg2
  obtain ⟨-, matrix_linear_le_lem_250, supp_deg_mem_lem, h_step_hyp_47926⟩ := h_step_hyp_14808 n X.α0 X.S0
  refine ⟨(p 0 / e1) • matrixLinearDef_296 h_mem_hyp_2934 PolynomialRingsNs244 X.S0 + ((p 1 / (2 * e1 * e2)) •
      matrixDef_452 (matrixLinearDef_296 h_mem_hyp_2934 PolynomialRingsNs244 X.S0) (matrixLinearDef_296 h_step_hyp_49720 BinaryPolynomial X.S0) + (p 2 / e2) • matrixLinearDef_296 h_step_hyp_49720 BinaryPolynomial X.S0),
    matrix_linear_le_lem_250 _ (supp_deg_mem_lem _ _ m1) _ (matrix_linear_le_lem_250 _ (supp_deg_mem_lem _ _ (h_step_hyp_47926 _ m1 _ log_sum_prod_exists_lem)) _ (supp_deg_mem_lem _ _ log_sum_prod_exists_lem)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, matrixDef_452, hx1, hx2]
  have h1 := he1.ne'
  have h2 := matrix_linear_eq_lem_6442.ne'
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> field_simp

theorem matrix_linear_eq_lem_9214 (h_step_hyp_14808 : IsMatrixLinearMemPred24) (h_step_hyp_19020 : IsMatrixLinearMemPred10) (h_step_hyp_42088 : IsMatrixLinearExistsPred608) : IsMatrixLinearEqPred1690 :=
  fun _ X => matrix_linear_eq_lem_724 h_step_hyp_14808 h_step_hyp_19020 h_step_hyp_42088 X

theorem matrix_linear_prop_lem_558 (h_step_hyp_14808 : IsMatrixLinearMemPred24) (h_step_hyp_19020 : IsMatrixLinearMemPred10) (h_step_hyp_42088 : IsMatrixLinearExistsPred608) (h_step_hyp_2602 : IsMatrixLinearExistsPred334) (h_step_hyp_45880 : IsMatrixLinearExistsPred434) (h_step_hyp_2706 : IsMatrixLinearLtPred64)
    (h_step_hyp_40356 : IsMatrixLinearLtPred10) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqZeroPred8) : MatrixLinearNs1428 := by
  intro n C α0 S0 h_mem_hyp_1504 coeff_ne_zero_of_val_lem hsub
  let X : ConvexMeasureNs30 n := ⟨C, α0, S0, h_mem_hyp_1504, coeff_ne_zero_of_val_lem, hsub⟩
  have h_step_hyp_36616 : IsMatrixLinearExistsPred294 X := matrix_linear_eq_lem_724 h_step_hyp_14808 h_step_hyp_19020 h_step_hyp_42088 X
  by_cases core_arithmetic_eq_lem_7230 : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (h_step_hyp_2602 n X h_step_hyp_36616 core_arithmetic_eq_lem_7230)
  right
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨i, hi, k, hk, hik, hz⟩ := core_arithmetic_eq_lem_7230
  obtain ⟨θ, h_step_hyp_528, hθ⟩ := h_step_hyp_45880 n X h_step_hyp_36616 i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨h_mem_hyp_2934, PolynomialRingsNs244, h_le_hyp_1830, hg1, e1, he1, hx1⟩, ⟨h_step_hyp_49720, BinaryPolynomial, h_step_hyp_43854, hg2, e2, matrix_linear_eq_lem_6442, hx2⟩⟩ := h_step_hyp_42088 n X i hi
  have t1 : ((PolynomialRingsNs244.e k : ℕ) : ℚ) • cont_measurable_norm_eq_lem (h_mem_hyp_2934 k 0 0 : ℚ) (h_mem_hyp_2934 k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (h_step_hyp_19020 n X h_mem_hyp_2934 PolynomialRingsNs244 h_le_hyp_1830 hg1)
    rw [hx1, matrix_linear_lt_lem_436] at this
    exact this
  have t2 : ((BinaryPolynomial.e k : ℕ) : ℚ) • cont_measurable_norm_eq_lem (h_step_hyp_49720 k 0 0 : ℚ) (h_step_hyp_49720 k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (h_step_hyp_19020 n X h_step_hyp_49720 BinaryPolynomial h_step_hyp_43854 hg2)
    rw [hx2, matrix_linear_lt_lem_286] at this
    exact this
  obtain ⟨hl, h1⟩ := matrix_linear_lt_lem_276 θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := matrix_linear_lt_lem_276 θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 matrix_linear_eq_lem_6442 _ t2
  obtain ⟨g, hg⟩ := matrix_linear_eq_zero_of_matrix_lem_102 h_step_hyp_2706 h_step_hyp_40356 θ _ _ _ _ _ _ h_step_hyp_528 hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (core_arithmetic_eq_lem_23628 n X i hi k hk hik θ h_step_hyp_528 hθ u hu)⟩

theorem matrix_linear_prop_lem_1968 (h_step_hyp_14808 : IsMatrixLinearMemPred24) (h_step_hyp_19020 : IsMatrixLinearMemPred10) (h_step_hyp_42088 : IsMatrixLinearExistsPred608) (h_step_hyp_2602 : IsMatrixLinearExistsPred334) (h_step_hyp_45880 : IsMatrixLinearExistsPred434) (h_step_hyp_2706 : IsMatrixLinearLtPred64)
    (h_step_hyp_40356 : IsMatrixLinearLtPred10) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqZeroPred8) : IsMatrixLinearEqPred474 :=
  matrix_linear_prop_lem_558 h_step_hyp_14808 h_step_hyp_19020 h_step_hyp_42088 h_step_hyp_2602 h_step_hyp_45880 h_step_hyp_2706 h_step_hyp_40356 core_arithmetic_eq_lem_23628

theorem matrix_linear_prop_lem_1346 (h_step_hyp_62540 : IsMatrixLinearIffPred18) (h1b : IsAbsMemPred14) (h_step_hyp_59336 : IsAbsExistsPred374) (h_step_hyp_30480 : IsMatrixLinearEqPred1694) (h_step_hyp_19634 : IsMatrixLinearEqPred872) (h2 : polynomialRingsDef_1182)
    (h3a : MatrixLinearStruct142) (h_step_hyp_14808 : IsMatrixLinearMemPred24) (h_step_hyp_19020 : IsMatrixLinearMemPred10) (h_step_hyp_42088 : IsMatrixLinearExistsPred608) (h_step_hyp_50878 : IsSubmoduleNePred) (h_step_hyp_2602 : IsMatrixLinearExistsPred334) (h_step_hyp_45880 : IsMatrixLinearExistsPred434)
    (h_step_hyp_2706 : IsMatrixLinearLtPred64) (h_step_hyp_40356 : IsMatrixLinearLtPred10) (h_step_hyp_23150 : IsMatrixLinearEqPred1024) (h_step_hyp_24122 : IsMatrixLinearNePred8) (h_step_hyp_20012 : IsMatrixLinearMemPred26) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqZeroPred8) : IsMatrixLinearEqPred1994 :=
  ⟨⟨h_step_hyp_62540, h1b, h_step_hyp_59336, h_step_hyp_30480, h_step_hyp_19634⟩, h2, ⟨h3a, h_step_hyp_14808, h_step_hyp_19020, h_step_hyp_42088, matrix_linear_eq_lem_9214 h_step_hyp_14808 h_step_hyp_19020 h_step_hyp_42088⟩, ⟨h_step_hyp_50878, h_step_hyp_2602, h_step_hyp_45880⟩,
    ⟨h_step_hyp_2706, h_step_hyp_40356, h_step_hyp_23150, h_step_hyp_24122, h_step_hyp_20012⟩, core_arithmetic_eq_lem_23628, matrix_linear_prop_lem_1968 h_step_hyp_14808 h_step_hyp_19020 h_step_hyp_42088 h_step_hyp_2602 h_step_hyp_45880 h_step_hyp_2706 h_step_hyp_40356 core_arithmetic_eq_lem_23628⟩

end

end PolynomialRingsNs360.I
