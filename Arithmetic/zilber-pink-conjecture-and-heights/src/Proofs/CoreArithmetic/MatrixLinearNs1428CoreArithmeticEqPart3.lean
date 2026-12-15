import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_eq_lem_12030 {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have core_arithmetic_exists_lem_758 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ core_arithmetic_exists_lem_758, Rat.num_div_den]

private lemma core_arithmetic_eq_lem_14622 (galois_mem_lem_4 : IsArtinGaloisMemPred24) (val_fld_3414 : IsMatrixDerivMemPred2) (γ : IsMultiplicativeSpectrumPoint g) (hγ : TensorLiouvilleNs68 4 γ.1 1) (τ : ArtinGaloisNs1088 g)
    (hτ : τ ∈ absDef_314 g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : PolynomialRingsNs1822 g → ℚ,
      artinGaloisDef_1422 τ (fun i => (y i : ℂ)) = κ * artinGaloisDef_1422 (arithmeticAction γ.1 τ) (complexAnalyticDef_30 ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, zmodDef_48⟩ := ((galois_mem_lem_4 g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := core_arithmetic_eq_lem_12030 y
  have h := zmodDef_48 N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (val_fld_3414 g).1, (val_fld_3414 g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, complexAnalyticDef_30, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma core_arithmetic_eq_lem_15438 (val_fld_3414 : IsMatrixDerivMemPred2) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (y : PolynomialRingsNs1822 g → ℂ) :
    AnalyticAt ℂ (artinGaloisDef_1422 (sym v)) y :=
  ((val_fld_3414 g).2 v core_arithmetic_eq_lem_15176 y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma matrix_eq_lem_2994 (γ : IsMultiplicativeSpectrumPoint g) :
    complexAnalyticDef_30 ℂ γ * Matrix.J (Fin g) ℂ * (complexAnalyticDef_30 ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have matrix_eq_zero_lem_168 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [matrix_eq_zero_lem_168] at h
  exact h

private lemma core_arithmetic_eq_lem_19586 (val_fld_3414 : IsMatrixDerivMemPred2) (γ : IsMultiplicativeSpectrumPoint g) {v v' : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (hv' : v' ∈ ArtinGaloisNs2080 g)
    (j : ArtinGaloisNs1088 g) (hP : complexAnalyticDef_30 ℂ γ * fromRows (sym v) (1 : ArtinGaloisNs1088 g) = fromRows (sym v') (1 : ArtinGaloisNs1088 g) * j)
    (κ : ℂ) (h_step_hyp_7972 : ∀ y, artinGaloisDef_1422 (sym v) y = κ * artinGaloisDef_1422 (sym v') (complexAnalyticDef_30 ℂ γ *ᵥ y)) (y : PolynomialRingsNs1822 g → ℂ) :
    j *ᵥ sumDef_598 (sym v) y = κ • sumDef_598 (sym v') (complexAnalyticDef_30 ℂ γ *ᵥ y) := by
  set A := complexAnalyticDef_30 ℂ γ with hA
  set CoreArithmeticNs684 := Matrix.J (Fin g) ℂ with h_mem_hyp_1720
  let L : (PolynomialRingsNs1822 g → ℂ) →L[ℂ] (PolynomialRingsNs1822 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (artinGaloisDef_1422 (sym v')) (fderiv ℂ (artinGaloisDef_1422 (sym v')) (L y)) (L y) :=
    (core_arithmetic_eq_lem_15438 val_fld_3414 hv' (L y)).differentiableAt.hasFDerivAt
  have diff_deriv_eq_lem_12 : ∀ η, fderiv ℂ (artinGaloisDef_1422 (sym v)) y η = κ * fderiv ℂ (artinGaloisDef_1422 (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have h_eq_hyp_9734 : artinGaloisDef_1422 (sym v) = fun y => κ * (artinGaloisDef_1422 (sym v') ∘ L) y := funext fun y => h_step_hyp_7972 y
    rw [h_eq_hyp_9734, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ sumDef_598 (sym v) y + (artinGaloisDef_1422 (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : ArtinGaloisNs1088 g) *ᵥ sumDef_598 (sym v') (A *ᵥ y) +
    (artinGaloisDef_1422 (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : CoreArithmeticNs684 *ᵥ X = κ • (Aᵀ *ᵥ (CoreArithmeticNs684 *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := diff_deriv_eq_lem_12 u
    rw [((val_fld_3414 g).2 v core_arithmetic_eq_lem_15176 y).2.2.1 u, ((val_fld_3414 g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have linear_recurrence_eq_lem_486 : (CoreArithmeticNs684 *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (CoreArithmeticNs684 *ᵥ X) := dotProduct_comm _ _
    have linear_recurrence_eq_lem_500 : (κ • (Aᵀ *ᵥ (CoreArithmeticNs684 *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (CoreArithmeticNs684 *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
    rw [← h_mem_hyp_1720, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have h_log_hyp_334 : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * CoreArithmeticNs684) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * CoreArithmeticNs684 * CoreArithmeticNs684 = -A := by rw [mul_assoc, h_mem_hyp_1720, J_squared, mul_neg, mul_one]
    have log_sum_prod_exists_lem : A * CoreArithmeticNs684 * (Aᵀ * CoreArithmeticNs684) = -1 := by rw [← mul_assoc, hA, h_mem_hyp_1720, matrix_eq_lem_2994, J_squared]
    rw [m1, log_sum_prod_exists_lem, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have h_eq_hyp_998 : fromRows (sym v') (1 : ArtinGaloisNs1088 g) *ᵥ (j *ᵥ sumDef_598 (sym v) y) =
      fromRows (sym v') (1 : ArtinGaloisNs1088 g) *ᵥ (κ • sumDef_598 (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, h_step_hyp_7972 y, mul_div_assoc] at h_log_hyp_334
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel h_log_hyp_334
  funext i
  have := congrFun h_eq_hyp_998 (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem core_arithmetic_eq_lem_17576 : IsComplexAnalyticEqPred302 := by
  intro galois_mem_lem_4 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 val_fld_3414 val_fld_2598 g γ hγ v core_arithmetic_eq_lem_15176
  obtain ⟨hden, hv', hP, -⟩ := (core_arithmetic_eq_lem_9840 g).2.2.2 γ v core_arithmetic_eq_lem_15176
  have hτ' : sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) := ((complex_analytic_mem_lem_50 g v).2 γ hden).2.1
  obtain ⟨κ, hκ, log_height_finrank_le_lem_62⟩ := core_arithmetic_eq_lem_14622 galois_mem_lem_4 val_fld_3414 γ hγ (sym v) core_arithmetic_eq_lem_15176
  rw [← hτ'] at log_height_finrank_le_lem_62
  let L : (PolynomialRingsNs1822 g → ℂ) →L[ℂ] (PolynomialRingsNs1822 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (complexAnalyticDef_30 ℂ γ))
  have hL : ∀ y, L y = complexAnalyticDef_30 ℂ γ *ᵥ y := fun y => rfl
  have h_step_hyp_7972 : ∀ y, artinGaloisDef_1422 (sym v) y = κ * artinGaloisDef_1422 (sym (complexAnalyticDef_36 γ v)) (complexAnalyticDef_30 ℂ γ *ᵥ y) := by
    have h0 := val_fld_2598 (PolynomialRingsNs1822 g) (fun y => artinGaloisDef_1422 (sym v) y - κ * artinGaloisDef_1422 (sym (complexAnalyticDef_36 γ v)) (L y))
      (fun y _ => (core_arithmetic_eq_lem_15438 val_fld_3414 core_arithmetic_eq_lem_15176 y).sub
        (analyticAt_const.mul ((core_arithmetic_eq_lem_15438 val_fld_3414 hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (log_height_finrank_le_lem_62 y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨h_step_hyp_7972 y, core_arithmetic_eq_lem_19586 val_fld_3414 γ core_arithmetic_eq_lem_15176 hv' _ hP κ h_step_hyp_7972 y⟩⟩

end MatrixLinearNs2372.MatrixLinearNs1428
