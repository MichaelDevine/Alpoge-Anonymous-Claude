import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs898MatrixLinearMvpoly
import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm
import Proofs.CoreArithmetic.MatrixLinearNs1428Mono
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
variable {G g r : ℕ}

theorem matrix_linear_le_of_matrix_abs_lem_14 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (h : ∀ i j, |Y⁻¹ i j| ≤ c) (ht : g * c < t)
    (h0 : 0 < t) (m : Fin g → ℝ) : m ⬝ᵥ m ≤ t * (m ⬝ᵥ Y *ᵥ m) := by
  have hs : Yᵀ = Y := hY.1
  have a1 := matrix_linear_prop_of_mvpoly_poly_lem_2 (S := -Y⁻¹) (IsSymm.neg hY.inv.1) (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact h i j) ht
  have a2 := ((hY.inv.posSemidef.conjTranspose_mul_mul_same (t • Y - 1)).add a1.posSemidef).dotProduct_mulVec_nonneg m
  rw [conjTranspose_eq_transpose_of_trivial, show (t • Y - 1)ᵀ * Y⁻¹ * (t • Y - 1) + (-Y⁻¹ + t • 1) = t • (t • Y - 1) by
    simp only [transpose_sub, transpose_smul, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hY.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hY.det_pos.ne'.isUnit]
    module, star_trivial, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec] at a2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right a2 h0 |> fun h => h)

theorem matrix_linear_eq_lem_10714 : IsComplexAnalyticEqPred46 := by
  rintro abelian_heights_eq_lem_2914 linear_recurrence_eq_lem_320 g r m _ U H β ⟨hβ, h_step_hyp_61992, C₂, h2⟩
  obtain ⟨C₁, h1⟩ := H.submodule_mem_lem_284
  have hm := fun u hu => H.mem _ (h_step_hyp_61992 (x := u) hu)
  obtain ⟨C, val_fld_5594, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ MatrixLinearNs4, ∀ i j, |(matrixLinearDef_1370 (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
    have convexMeasureDef_642 : 0 ≤ Real.log (2 + |C₂|) := Real.log_nonneg (by linarith [abs_nonneg C₂])
    refine ⟨|C₁| * (Real.log (2 + |C₂|) + |C₂|), by positivity, fun u hu i j => (h1 _ (h_step_hyp_61992 hu) i j).trans ?_⟩
    have h0 : 0 < u.im := hu
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg (by linarith [norm_nonneg (U.x (β u))])) (abs_nonneg _)
    have a1 : 1 ≤ Real.exp (|C₂| * u.im) := Real.one_le_exp (by positivity)
    have a2 := (h2 u hu).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le)) (Real.exp_pos _).le (abs_nonneg _))
    have a3 := Real.log_le_log (x := 2 + ‖U.x (β u)‖) (y := (2 + |C₂|) * Real.exp (|C₂| * u.im)) (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a3
    nlinarith [mul_nonneg convexMeasureDef_642 h0.le, abs_nonneg C₂]
  obtain ⟨N, w, a1, a2⟩ := shift abelian_heights_eq_lem_2914 hβ hm hC
  obtain ⟨C', hC'⟩ := linear_recurrence_eq_lem_320 _ _ a1 fun u hu => (a2 u hu).1
  have hs : ∀ u ∈ MatrixLinearNs4, mvpolyPolySuppDef_10 (tau_2 (sym (β u))) ∈ ArtinGaloisNs2080 g := fun u hu =>
    show sym _ ∈ absDef_314 g from (matrix_eq_lem_2478 (matrix_inj_lt_lem_2 _)).symm ▸ (hm u hu).2
  obtain ⟨C'', hC''⟩ := linear_recurrence_eq_lem_320 g (fun u => mvpolyPolySuppDef_10 (tau_2 (sym (β u)))) (fun u hu => (cont_eq_lem_54 _).comp (hβ u hu)) hs
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ≤ K ∧ |C'| * 5 + |N| * 3 * ‖w‖ ≤ K ∧ |C''| * 5 ≤ K ∧
      g * (|C''| * 5) < K := by
    have mvpoly_poly_eq_lem_1986 : 0 ≤ |C'| * 5 + |N| * 3 * ‖w‖ := by positivity
    have polynomial_rings_eq_lem_4406 : 0 ≤ |C''| * 5 := by positivity
    have polynomial_rings_eq_lem_3516 : 0 ≤ g * (|C''| * 5) := by positivity
    refine ⟨1 + 2 * C + (|C'| * 5 + |N| * 3 * ‖w‖) + |C''| * 5 + g * (|C''| * 5), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, linear_recurrence_eq_lem_486, fun u hx hy => ?_⟩
  have h0 : 0 < u.im := by linarith
  have hu : u ∈ MatrixLinearNs4 := h0
  have mvpoly_poly_eq_lem_1986 : u.im ≤ Real.exp (K * u.im) := by nlinarith [Real.add_one_le_exp (K * u.im)]
  have matrix_linear_eq_lem_4104 := Real.exp_pos (K * u.im)
  have polynomial_rings_eq_lem_4406 : ackermannBound u ≤ 5 * Real.exp (K * u.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 (by norm_num))
    rw [ackermannBound, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, I_re, add_zero, add_im, I_im]
    nlinarith [abs_le.1 hx]
  have polynomial_rings_eq_lem_3516 : ‖u + I‖ ≤ 3 * Real.exp (K * u.im) := by
    have := norm_add_le u I
    have := norm_le_abs_re_add_abs_im u
    rw [norm_I, abs_of_pos h0] at *
    linarith
  have polynomial_rings_exists_lem_690 : ∀ c : ℝ, c * ackermannBound u ≤ |c| * 5 * Real.exp (K * u.im) := fun c => by
    rw [mul_assoc]; exact mul_le_mul (le_abs_self c) polynomial_rings_eq_lem_4406 (sqrt_le_lem_72 hu) (abs_nonneg c)
  refine ⟨⟨fun p => ((hC'' u hu).1 p).trans ((polynomial_rings_exists_lem_690 _).trans (mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_372 matrix_linear_eq_lem_4104.le)),
    matrix_linear_le_of_matrix_abs_lem_14 (hs u hu).2 (fun i j => ((hC'' u hu).2 (.inr i) (.inl j)).trans (polynomial_rings_exists_lem_690 _)) ?_ (by positivity)⟩,
    fun p => le_trans ?_ (mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_844 matrix_linear_eq_lem_4104.le), fun i j => ?_⟩
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right core_arithmetic_le_of_matrix_zmod_lem matrix_linear_eq_lem_4104
  · have c1 := ((hC' u hu).1 p).trans (polynomial_rings_exists_lem_690 _)
    have c2 := norm_sub_le ((β u + (N * (u + I)) • w) p) (N * (u + I) * w p)
    have matrix_linear_eq_lem_12938 := mul_le_mul (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (abs_nonneg N)) (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
    rw [show (β u + (N * (u + I)) • w) p - N * (u + I) * w p = β u p from add_sub_cancel_right _ _, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs] at c2
    linarith
  · refine (Real.exp_le_exp.2 ((hC u hu i j).trans (?_ : _ ≤ K * u.im))).trans (le_mul_of_one_le_left matrix_linear_eq_lem_4104.le linear_recurrence_eq_lem_486)
    nlinarith [mul_nonneg val_fld_5594 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 linear_recurrence_eq_lem_500) h0.le]

theorem sum_eq_lem_32 (τ : ArtinGaloisNs1088 g) : (fromRows τ (1 : ArtinGaloisNs1088 g))ᴴ * (Matrix.J (Fin g) ℂ * fromRows τ (1 : ArtinGaloisNs1088 g)) = τ - τᴴ := by
  rw [Matrix.J, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]
theorem matrix_linear_eq_lem_7178 (γ : IsMultiplicativeSpectrumPoint g) {τ τ' D : ArtinGaloisNs1088 g} (hτ' : τ'.IsSymm)
    (h : complexAnalyticDef_30 ℂ γ * fromRows τ (1 : ArtinGaloisNs1088 g) = fromRows τ' (1 : ArtinGaloisNs1088 g) * D) (j : Fin g) : (τ j j).im =
      (fun i => (D i j).re) ⬝ᵥ τ'.map im *ᵥ (fun i => (D i j).re) + (fun i => (D i j).im) ⬝ᵥ τ'.map im *ᵥ fun i => (D i j).im := by
  have e1 : (complexAnalyticDef_30 ℂ γ)ᴴ * Matrix.J (Fin g) ℂ * complexAnalyticDef_30 ℂ γ = Matrix.J (Fin g) ℂ := by
    have matrix_eq_zero_lem_168 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    have := congrArg (·.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 γ.2)
    simp only [Matrix.map_mul, matrix_eq_zero_lem_168] at this
    rw [show (complexAnalyticDef_30 ℂ γ)ᴴ = γ.1ᵀ.map (Int.castRingHom ℂ) by ext i j; simp [complexAnalyticDef_30]]
    exact this
  have e2 : τ - τᴴ = Dᴴ * ((τ' - τ'ᴴ) * D) := by
    rw [← sum_eq_lem_32, ← sum_eq_lem_32, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (complexAnalyticDef_30 ℂ γ)ᴴ, ← conjTranspose_mul, h, e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have matrix_linear_eq_lem_9940 := congrArg (fun A : ArtinGaloisNs1088 g => (A j j).im) e2
  simp only [Matrix.mul_apply, Finset.mul_sum, im_sum, Matrix.sub_apply, conjTranspose_apply, sub_im, star_def, conj_im,
    sub_neg_eq_add] at matrix_linear_eq_lem_9940
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul (τ j j).im, matrix_linear_eq_lem_9940]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hτ'.apply i k]
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
  ring

theorem matrix_linear_eq_lem_9400 : IsComplexAnalyticEqPred314 := by
  intro a2 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 g M 𝒯 hL
  obtain ⟨-, -, -, coeff_ne_zero_of_val_lem, -, -, h_step_hyp_28838, -⟩ := a2 g M 𝒯 hL
  obtain ⟨-, -, c', c, η, hc, hcc, -, h_step_hyp_26672, -, hB⟩ := hL
  obtain ⟨C, δ, hδ, h_exists_hyp_268⟩ := hB.decay
  refine ⟨1 + g.factorial * c⁻¹ ^ g / δ ^ 2, g, fun v core_arithmetic_eq_lem_15176 X hX hs => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_hyp_26672 _ core_arithmetic_eq_lem_15176
  replace hγ := core_arithmetic_eq_lem_6108 hc hcc hγ
  obtain ⟨-, e1, e2, -⟩ := (complex_analytic_mem_lem_50 g v).2 γ ((core_arithmetic_eq_lem_9840 g).2.2.2 γ v core_arithmetic_eq_lem_15176).1
  rw [e1] at e2
  have mvpoly_poly_eq_lem_1986 : ∀ (m : Fin g → ℝ) (i), c ^ 2 * m i ^ 2 ≤ m ⬝ᵥ (arithmeticAction γ.1 (sym v)).map im *ᵥ m := fun m i => by
    refine le_trans ?_ (hγ.2.2.2.1 m)
    rw [sq c, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hγ.2.1 i) (sq_nonneg _)).trans (Finset.single_le_sum
      (f := fun i => (arithmeticAction γ.1 (sym v) i i).im * m i ^ 2) (fun k _ => mul_nonneg (hc.le.trans (hγ.2.1 k)) (sq_nonneg _))
      (Finset.mem_univ i))) hc.le
  have polynomial_rings_eq_lem_4406 : ∀ i j, ‖den γ.1 (sym v) i j‖ ≤ c⁻¹ * X := fun i j => by
    have a1 := (add_le_add (mvpoly_poly_eq_lem_1986 _ i) (mvpoly_poly_eq_lem_1986 _ i)).trans_eq (matrix_linear_eq_lem_7178 γ hγ.1.1 e2 j).symm
    have a2 := (im_le_norm _).trans (hs.1 (primeDef_258 j j))
    rw [← matrix_linear_lt_lem_224 v j j] at a2
    rw [le_inv_mul_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Complex.sq_norm, normSq_apply]
    nlinarith
  have polynomial_rings_eq_lem_3516 : ‖(den γ.1 (sym v)).det‖ ≤ g.factorial * (c⁻¹ * X) ^ g := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) polynomial_rings_eq_lem_4406
    rwa [Fintype.card_fin, nsmul_eq_mul] at this
  obtain ⟨⟨i, hi⟩, -⟩ := h_exists_hyp_268 _ hγ
  have polynomial_rings_exists_lem_690 := pow_le_pow_left₀ hδ.le (hi.trans (norm_le_pi_norm _ i)) 2
  rw [h_step_hyp_28838 γ _ core_arithmetic_eq_lem_15176] at polynomial_rings_exists_lem_690
  have core_arithmetic_le_lem_4402 := norm_pos_iff.2 (coeff_ne_zero_of_val_lem _ core_arithmetic_eq_lem_15176)
  have val_fld_2500 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖⁻¹ ^ 2 ≤ g.factorial * c⁻¹ ^ g / δ ^ 2 * X ^ g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀' (by positivity), mul_assoc _ _ (X ^ g),
      ← mul_pow]
    exact polynomial_rings_exists_lem_690.trans (mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_3516 (by positivity))
  have val_fld_2352 := one_le_pow₀ hX (n := g)
  nlinarith [sq_nonneg (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖⁻¹ - 1), inv_pos.2 core_arithmetic_le_lem_4402]

end OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898
