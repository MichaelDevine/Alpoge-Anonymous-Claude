import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.PolynomialRings.PolynomialRingsNs432MvpolyPolySupp
import Proofs.WittSubspace.WittSubspaceNs2Matrix2

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2 Module NumberField DynamicalSetting MvPolynomial Height WittSubspaceNs926
open scoped Classical

theorem card_eq_lem_290 : IsWittSubspaceEqPred604 := by
  rintro ⟨c₀, prod_eq_of_matrix_sum_lem, hD⟩
  have h_step_hyp_26096 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => Fintype.card (MatrixLinearNs1568 p.2.1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    fun_prop
  have hc1 : ∀ d s : ℕ, (1 : ℝ) ≤ (Fintype.card (MatrixLinearNs1568 s) + 1) * (2 * d + 4) := fun d s =>
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => expDef_4 (p.2.2.2.val / ((Fintype.card (MatrixLinearNs1568 p.2.1) + 1) * (2 * p.1 + 4))) :=
    ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) ((h_step_hyp_26096.matrix_det_eq_lem_2.polynomial_rings_eq_lem_6698 (.const 1)).polynomial_rings_eq_lem_2186 (by fun_prop)) fun p => hc1 p.1 p.2.1
  refine ⟨fun p => c₀ (Fintype.card (MatrixLinearNs1568 p.2.1), max p.1 p.2.1, p.2.2.1 + 6,
    expDef_4 (p.2.2.2.val / ((Fintype.card (MatrixLinearNs1568 p.2.1) + 1) * (2 * p.1 + 4)))),
    prod_eq_of_matrix_sum_lem.comp (h_step_hyp_26096.mvpoly_poly_eq_lem_28 (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) core_arithmetic_eq_lem_17194))), fun d s A ε hε a₀ hA => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card (MatrixLinearNs1568 s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, IsConvexMeasureExistsPred82, hZc, H⟩ := hD (MatrixLinearNs1568 s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
      (a₀ + 6) (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_image] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨π, -, rfl⟩) | ⟨τ, -, rfl⟩
        · exact (PolynomialRingsNs432.mvpoly_poly_deriv_le_lem_18 _ q).trans ((hA q hq).trans (Nat.le_add_right _ _))
        · refine (PolynomialRingsNs432.polynomial_rings_le_of_mvpoly_poly_lem_190 _ _).trans ((Nat.add_le_add_left (PolynomialRingsNs432.polynomial_rings_le_of_mvpoly_poly_lem_190 _ _) _).trans ?_)
          rw [PolynomialRingsNs432.mvpoly_poly_tot_deg_le_lem_140, PolynomialRingsNs432.mvpoly_poly_tot_deg_le_lem_140, PolynomialRingsNs432.mvpoly_poly_tot_deg_le_lem_140]
          omega
        · refine (PolynomialRingsNs432.polynomial_rings_le_of_mvpoly_poly_lem_190 _ _).trans ((Nat.add_le_add_right (PolynomialRingsNs432.mvpoly_poly_le_lem_72 _ _) _).trans ?_)
          rw [PolynomialRingsNs432.mvpoly_poly_tot_deg_le_lem_140]
          omega)
  refine ⟨Z, IsConvexMeasureExistsPred82, hZc, fun E _ _ b hd hb polynomial_rings_eq_lem_496 => ?_⟩
  have artin_galois_eq_lem_6832 := deriv_separable_ne_zero_lem b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (IsConvexMeasureExistsPred2 b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [polynomial_rings_eq_lem_496 i, artin_galois_eq_lem_6832 π, div_ne_zero (artin_galois_eq_lem_6832 _) (artin_galois_eq_lem_6832 _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      convex_measure_le_lem_54 b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / IsConvexMeasureExistsPred2 b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [IsConvexMeasureExistsPred2, abelian_heights_lt_lem_46, hπ])
    change matrixDef_2 _ _ _ = 0 at this
    rw [mvpoly_poly_eq_lem_384, mvpoly_poly_eq_lem_384, mvpoly_poly_deriv_eq_lem_210, mvpoly_poly_deriv_eq_lem_210, mvpoly_poly_deriv_eq_lem_210, sub_eq_zero] at this
    simp [convex_measure_le_lem_54, this, IsConvexMeasureExistsPred2, abelian_heights_lt_lem_46, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → convex_measure_le_lem_54 b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [convex_measure_le_lem_54, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → convex_measure_le_lem_54 b (fun i => U a (.inl i)) (i, j) - convex_measure_le_lem_54 b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / IsConvexMeasureExistsPred2 b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [IsConvexMeasureExistsPred2, artin_galois_eq_lem_6832])
    change matrixDef_2 _ _ _ = 0 at this
    rw [mvpoly_poly_eq_lem_384, matrix_linear_ne_zero_lem_544, mvpoly_poly_deriv_eq_lem_210, mvpoly_poly_deriv_eq_lem_210, mvpoly_poly_deriv_eq_lem_210, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := artin_galois_eq_lem_6832 (i, j)
    have := artin_galois_eq_lem_6832 (i, l)
    simp only [IsConvexMeasureExistsPred2, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change matrixDef_2 _ _ _ = 0 at this
    rwa [mvpoly_poly_deriv_eq_lem_84] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have core_arithmetic_eq_lem_23628 : ∀ l, v (U a l / IsConvexMeasureExistsPred2 b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => tot_deg_le_lem_52 b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => core_arithmetic_eq_lem_23628 (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact core_arithmetic_eq_lem_23628 _
  · obtain ⟨ρ, hρ, core_arithmetic_eq_lem_23628⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 norm_le_lem_26 hc3 using core_arithmetic_eq_lem_23628 w hw
    have core_arithmetic_eq_lem_15176 : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => witt_subspace_le_of_padic_norm_prime_lem w.1 core_arithmetic_eq_lem_15176 p hp hw (ρ a) (hρ a)
    have h_dvd_hyp_98 := fun a l => tensor_liouville_le_lem_8 w.1 core_arithmetic_eq_lem_15176 hw (h7 a) (hc3 l a)
    have h_eq_hyp_32 : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / IsConvexMeasureExistsPred2 b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (polynomial_rings_eq_lem_496 i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (h_eq_hyp_32 a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((h_dvd_hyp_98 a _).1 (hc1 _)))
    · refine (h_eq_hyp_32 a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (h_dvd_hyp_98 a _).2 (norm_le_lem_26 (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (h_dvd_hyp_98 a _).2 (norm_le_lem_26 _ ?_)
      have := artin_galois_eq_lem_6832 (i, l)
      simp only [abelian_heights_lt_lem_46, hl.symm, if_false] at this
      simp only [IsConvexMeasureExistsPred2, Sum.elim_inr, abelian_heights_lt_lem_46, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end Arithmetic2.EffectiveForm
