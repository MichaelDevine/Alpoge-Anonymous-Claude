import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace WittSubspaceNs734

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_eq_of_mvpoly_poly_lem_220 {R : Type} [CommRing R] {G : MvPolynomial (Fin 2) R} {n : ℕ}
    (hG : G.IsHomogeneous n) (c x y : R) : coeffSumDef_4 G (c * x) (c * y) = c ^ n * coeffSumDef_4 G x y := by
  unfold coeffSumDef_4
  have core_arithmetic_eq_lem_15176 : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    funext i
    fin_cases i <;> rfl
  rw [core_arithmetic_eq_lem_15176, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : (∑ i ∈ m.support, m i) = n := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem discr_abs_le_lem_10 : 0 ≤ discrLogAbsDef_6 F := by
  unfold discrLogAbsDef_6
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

theorem log_height_le_lem_88 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem witt_subspace_le_of_inf_place_exp_lem {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) :
    logHeightFinrankDef_2 x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    simpa using h (InfinitePlace.mk φ)
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold logHeightFinrankDef_2
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) := Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem submodule_eq_lem_442 {R : Type} [CommRing R] (x y j : R) : Ideal.span {x + j * y, y} = Ideal.span {x, y} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))),
      Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    have h := Ideal.sub_mem (Ideal.span {x + j * y, y})
      (Ideal.subset_span (show x + j * y ∈ ({x + j * y, y} : Set R) by simp))
      (Ideal.mul_mem_left _ j (Ideal.subset_span (show y ∈ ({x + j * y, y} : Set R) by simp)))
    simpa using h

end WittSubspaceNs734

open WittSubspaceNs734 in
theorem witt_subspace_eq_lem_928 : WittSubspaceNs734 := by
  intro h_step_hyp_11990 h_le_hyp_4390 h_step_hyp_13276 hAlg hCoeff _ F _ _ q G B a b hG hhom hB h_step_hyp_18880 hb zmodDef_48
  obtain ⟨a₁, μ, hμ, hab, hmax, hnorm⟩ := h_step_hyp_11990 F a b hb
  have h_ne_zero_hyp_366 : (μ : F) ≠ 0 := by exact_mod_cast hμ
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have matrix_linear_exists_lem_288 : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff h_ne_zero_hyp_366 hbF]
    have h : ((a₁ * b : 𝓞 F) : F) = ((μ * a : 𝓞 F) : F) := by rw [hab]
    push_cast at h
    linear_combination h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_le_hyp_4390 F a₁ μ hμ (by rw [matrix_linear_exists_lem_288]; exact hmax)
  rw [matrix_linear_exists_lem_288] at polynomial_rings_le_of_mvpoly_poly_lem_152
  obtain ⟨j, hj, hj0, h_step_hyp_29518⟩ := h_step_hyp_13276 F q G hG hhom a₁ μ _ polynomial_rings_le_of_mvpoly_poly_lem_152
  have val_fld_2938 : coeffSumDef_4 G a₁ μ ≠ 0 := by
    intro h0
    have e : μ ^ q * coeffSumDef_4 G a b = b ^ q * coeffSumDef_4 G a₁ μ := by
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_220 hhom μ a b, ← witt_subspace_eq_of_mvpoly_poly_lem_220 hhom b a₁ μ,
        mul_comm b a₁, hab, mul_comm b μ]
    rw [h0, mul_zero] at e
    exact mul_ne_zero (pow_ne_zero _ hμ) zmodDef_48 e
  have hL : 0 ≤ AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F := add_nonneg (log_height_le_lem_88 _) discr_abs_le_lem_10
  have hM : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (μ : F)) ≤ Real.exp (AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F) := by
    intro w
    have hpos : 0 < max (w (a₁ : F)) (w (μ : F)) :=
      lt_max_of_lt_right (InfinitePlace.pos_iff.2 h_ne_zero_hyp_366)
    exact (Real.log_le_iff_le_exp hpos).1 (hmax w)
  have h_lt_hyp_1456 : (j : ℝ) ≤ finrank ℚ F + q := by exact_mod_cast hj
  refine ⟨a₁ + j * μ, μ, j, by rw [add_sub_cancel_right]; exact hab, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.1 a₁ μ]
    exact val_fld_2938
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.2.1]
    exact hj0
  · intro i
    have h1 := hCoeff F q G B j hhom hB h_step_hyp_18880 i
    have h2 : Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log (2 * (finrank ℚ F + q + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  · intro w
    push_cast
    exact h_step_hyp_29518 w
  · have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by positivity
    refine witt_subspace_le_of_inf_place_exp_lem (by have := Real.log_nonneg     (by linarith : (1 : ℝ) ≤ finrank ℚ F + q + 1); linarith)
      fun w => ?_
    rw [Real.exp_add, Real.exp_log hn]
    have h1 : w ((a₁ + j * μ : 𝓞 F) : F) ≤ w (a₁ : F) + j * w (μ : F) := by
      push_cast
      calc w ((a₁ : F) + j * μ) ≤ w (a₁ : F) + w ((j : F) * μ) := w.1.add_le _ _
        _ = w (a₁ : F) + j * w (μ : F) := by rw [map_mul, InfinitePlace.map_natCast]
    have ha := (le_max_left _ _).trans (hM w)
    have hm := (le_max_right _ _).trans (hM w)
    have hj' : (j : ℝ) * w (μ : F) ≤ j * Real.exp (AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)
    have he := Real.exp_pos (AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F)
    nlinarith
  · exact witt_subspace_le_of_inf_place_exp_lem hL fun w => (le_max_right _ _).trans (hM w)
  · rw [submodule_eq_lem_442]
    exact hnorm

end Arithmetic2.WittSubspaceNs82
