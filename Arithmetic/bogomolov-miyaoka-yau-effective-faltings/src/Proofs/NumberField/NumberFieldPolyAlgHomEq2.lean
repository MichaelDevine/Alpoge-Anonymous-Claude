import Proofs.NumberField.NumberFieldPlacePolyEq9

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

namespace AuxNs2448

theorem prod_eq_of_poly_complex_lem_3 {f : ℂ[X]} {s : ℂ} (hs : s ≠ 0) {d : ℕ} {w : Fin d → ℂ}
    (h : f.comp (C s * X) = C (s ^ d) * ∏ i, (X - C (w i))) : f = ∏ i, (X - C (s * w i)) := by
  refine Polynomial.funext fun x => ?_
  have h1 := congrArg (eval (x / s)) h
  simp only [eval_comp, eval_mul, eval_C, eval_X, eval_prod, eval_sub, mul_div_cancel₀ x hs] at h1 ⊢
  rw [h1, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_sub, mul_div_cancel₀ x hs]

theorem poly_complex_ne_zero_of_alg_hom_lem {f : ℤ[X]} {d : ℕ} {α : Fin d → ℂ} (h : f.map (algebraMap ℤ ℂ) = ∏ i, (X - C (α i))) :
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

theorem norm_finset_eq_of_alg_hom_lem {D : ℤ} {d : ℕ} {w : Fin d → ℂ}
    (h : algebraMap ℤ ℂ D = ∏ i, ∏ j ∈ Finset.Ioi i, ((√2 : ℝ) * w i - (√2 : ℝ) * w j) ^ 2) :
    |(D : ℝ)| = (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 := by
  rw [← Complex.norm_intCast, ← eq_intCast (algebraMap ℤ ℂ), h, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← mul_sub, norm_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]

end AuxNs2448

theorem aux_lem_1482 : auxDef_11049 := by
  intro aux_sym_4142 h_step_5468 hroots hint e he
  obtain ⟨B₁, hB₁, h₁⟩ := h_step_5468 e he
  obtain ⟨B₂, hB₂, h₂⟩ := hroots e he
  obtain ⟨B₃, h_step_1611, h₃⟩ := hint e
  set c : ℝ := ∏ i : Fin (2 * e + 1), ∏ _j ∈ Finset.Ioi i, (2 : ℝ) with hc
  have hc1 : 1 ≤ c := Finset.one_le_prod₀ fun _ _ => Finset.one_le_prod₀ fun _ _ => one_le_two
  have hBc : B₁ ≤ B₁ * c := le_mul_of_one_le_right (by linarith) hc1
  refine ⟨B₁ * c + B₂ + B₃, by linarith, fun M => ?_⟩
  obtain ⟨t, f, ht, hsize, hf⟩ := h₃ (max M (max B₁ B₂))
  simp only [max_le_iff] at ht
  obtain ⟨w, hw, aux_sym_8976, aux_sym_10764⟩ := h₁ t ht.2.1
  obtain ⟨hw0, i, j, hi, hj⟩ := h₂ t w ht.2.2 hw
  have hs1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have aux_sym_5060 : f.map (algebraMap ℤ ℂ) = _ := AuxNs2448.prod_eq_of_poly_complex_lem_3 hs (hw ▸ hf)
  obtain ⟨hm, hmem, hcoeff⟩ := AuxNs2448.poly_complex_ne_zero_of_alg_hom_lem aux_sym_5060
  obtain ⟨aux_sym_8921, hD⟩ := aux_sym_4142 ℤ ℂ f _ _ hm.ne_zero (of_poly_alg_hom_lem_10 hm aux_sym_5060)
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hD
  have habs := AuxNs2448.norm_finset_eq_of_alg_hom_lem hD
  rw [← hc] at habs
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2
  have hP : 0 ≤ P := by positivity
  have aux_sym_9449 : 0 ≤ t := by linarith [ht.2.1]
  have hnorm : ∀ k, ‖((√2 : ℝ) : ℂ) * w k‖ = √2 * ‖w k‖ := fun k => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨t, f, ht.1, hm, aux_sym_8921, hcoeff fun k => mul_ne_zero hs (hw0 k), hsize.trans ?_, aux_sym_8976.trans ?_, ?_, _, hmem i,
    _, hmem j, hi.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) aux_sym_9449
  · rw [habs]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_left hP hc1) hP (by linarith)
  · calc _ ≤ c * (B₁ * t) := habs ▸ mul_le_mul_of_nonneg_left aux_sym_10764 (by linarith)
      _ = B₁ * c * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) aux_sym_9449
  · rw [hnorm]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_left (norm_nonneg _) hs1) (norm_nonneg _) (by linarith)
  · rw [hnorm, hnorm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hj (by positivity)

end aux_sym_5167.aux_sym_7962.aux_sym_6479
