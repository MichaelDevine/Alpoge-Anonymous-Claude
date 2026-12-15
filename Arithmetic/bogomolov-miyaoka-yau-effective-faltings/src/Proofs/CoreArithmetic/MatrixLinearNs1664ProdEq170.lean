import Proofs.WittSubspace.MatrixLinearNs1664ProdEqNat

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

namespace CoreArithmeticNs1396

theorem prod_eq_lem_170 {f : ℂ[X]} {s : ℂ} (hs : s ≠ 0) {d : ℕ} {w : Fin d → ℂ}
    (h : f.comp (C s * X) = C (s ^ d) * ∏ i, (X - C (w i))) : f = ∏ i, (X - C (s * w i)) := by
  refine Polynomial.funext fun x => ?_
  have h1 := congrArg (eval (x / s)) h
  simp only [eval_comp, eval_mul, eval_C, eval_X, eval_prod, eval_sub, mul_div_cancel₀ x hs] at h1 ⊢
  rw [h1, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_sub, mul_div_cancel₀ x hs]

theorem coeff_ne_zero_of_prod_lem_2 {f : ℤ[X]} {d : ℕ} {α : Fin d → ℂ} (h : f.map (algebraMap ℤ ℂ) = ∏ i, (X - C (α i))) :
    f.Monic ∧ (∀ i, α i ∈ f.rootSet ℂ) ∧ ((∀ i, α i ≠ 0) → f.coeff 0 ≠ 0) := by
  have hm : f.Monic := monic_of_injective (algebraMap ℤ ℂ).injective_int
    (h ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
  refine ⟨hm, fun i => ?_, fun h0 h1 => ?_⟩
  · rw [hm.mem_rootSet, ← eval_map_algebraMap, h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · have h2 := congrArg (eval 0) h
    rw [← coeff_zero_eq_eval_zero, coeff_map, h1, map_zero, eval_prod, eq_comm, Finset.prod_eq_zero_iff] at h2
    obtain ⟨i, -, hi⟩ := h2
    exact h0 i (by simpa using hi)

theorem norm_abs_prod_mem_lem {D : ℤ} {d : ℕ} {w : Fin d → ℂ}
    (h : algebraMap ℤ ℂ D = ∏ i, ∏ j ∈ Finset.Ioi i, ((√2 : ℝ) * w i - (√2 : ℝ) * w j) ^ 2) :
    |(D : ℝ)| = (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 := by
  rw [← Complex.norm_intCast, ← eq_intCast (algebraMap ℤ ℂ), h, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← mul_sub, norm_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]

end CoreArithmeticNs1396

theorem core_arithmetic_eq_lem_1010 : IsWittSubspaceEqPred1236 := by
  intro core_arithmetic_prop_of_abs_lem_6 h_step_hyp_6262 hroots hint e he
  obtain ⟨B₁, hB₁, h₁⟩ := h_step_hyp_6262 e he
  obtain ⟨B₂, hB₂, h₂⟩ := hroots e he
  obtain ⟨B₃, h_not_hyp_12, h₃⟩ := hint e
  set c : ℝ := ∏ i : Fin (2 * e + 1), ∏ _j ∈ Finset.Ioi i, (2 : ℝ) with hc
  have hc1 : 1 ≤ c := Finset.one_le_prod₀ fun _ _ => Finset.one_le_prod₀ fun _ _ => one_le_two
  have hBc : B₁ ≤ B₁ * c := le_mul_of_one_le_right (by linarith) hc1
  refine ⟨B₁ * c + B₂ + B₃, by linarith, fun M => ?_⟩
  obtain ⟨t, f, ht, hsize, hf⟩ := h₃ (max M (max B₁ B₂))
  simp only [max_le_iff] at ht
  obtain ⟨w, hw, polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42⟩ := h₁ t ht.2.1
  obtain ⟨hw0, i, j, hi, hj⟩ := h₂ t w ht.2.2 hw
  have hs1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have mvpoly_poly_coeff_eq_lem_106 : f.map (algebraMap ℤ ℂ) = _ := CoreArithmeticNs1396.prod_eq_lem_170 hs (hw ▸ hf)
  obtain ⟨hm, hmem, hcoeff⟩ := CoreArithmeticNs1396.coeff_ne_zero_of_prod_lem_2 mvpoly_poly_coeff_eq_lem_106
  obtain ⟨IsPolyCoeffNatDegLePred6, hD⟩ := core_arithmetic_prop_of_abs_lem_6 ℤ ℂ f _ _ hm.ne_zero (witt_subspace_prop_of_prod_lem_4 hm mvpoly_poly_coeff_eq_lem_106)
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hD
  have habs := CoreArithmeticNs1396.norm_abs_prod_mem_lem hD
  rw [← hc] at habs
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2
  have hP : 0 ≤ P := by positivity
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith [ht.2.1]
  have hnorm : ∀ k, ‖((√2 : ℝ) : ℂ) * w k‖ = √2 * ‖w k‖ := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨t, f, ht.1, hm, IsPolyCoeffNatDegLePred6, hcoeff fun k => mul_ne_zero hs (hw0 k), hsize.trans ?_, polynomial_rings_le_of_mvpoly_poly_lem_152.trans ?_, ?_, _, hmem i,
    _, hmem j, hi.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318
  · rw [habs]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_left hP hc1) hP (by linarith)
  · calc _ ≤ c * (B₁ * t) := habs ▸ mul_le_mul_of_nonneg_left mvpoly_poly_ideal_exists_lem_42 (by linarith)
      _ = B₁ * c * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318
  · rw [hnorm]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_left (norm_nonneg _) hs1) (norm_nonneg _) (by linarith)
  · rw [hnorm, hnorm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hj (by positivity)

end Arithmetic2.MilnorWood.MatrixLinearNs1664
