module
public import Proofs.AbelianHeights.MatrixAbsMatrix

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MeasureTheory Matrix

variable {g : ℕ}

private def matrixDef_132 (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun idealDef_14 := (fun j => (idealDef_14.1 j : ℂ)) + τ *ᵥ fun j => (idealDef_14.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma convex_measure_eq_of_matrix_lem_58 (τ : Matrix (Fin g) (Fin g) ℂ)
    (idealDef_14 : (Fin g → ℝ) × (Fin g → ℝ)) :
    matrixDef_132 τ idealDef_14 = (fun j => (idealDef_14.1 j : ℂ)) + τ *ᵥ fun j => (idealDef_14.2 j : ℂ) :=
  rfl

private lemma convex_measure_eq_of_matrix_lem_76 (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma inj_prop_of_matrix_lem_16 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Function.Injective (matrixDef_132 τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have core_arithmetic_eq_of_has_deriv_lem : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [convex_measure_eq_of_matrix_lem_58, convex_measure_eq_of_matrix_lem_76] using this
    simp [core_arithmetic_eq_of_has_deriv_lem] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [convex_measure_eq_of_matrix_lem_58, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma surj_prop_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Function.Surjective (matrixDef_132 τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (inj_prop_of_matrix_lem_16 hτ)

private lemma convex_measure_mem_of_matrix_lem_8 (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    matrixDef_132 τ (x, y) - IsMvpolyPolyMatrixLtPred12 τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ IsMatrixAbsMatrixExistsPred2 τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [IsMvpolyPolyMatrixLtPred12, convex_measure_eq_of_matrix_lem_58, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma convex_measure_mem_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {M : ℕ}
    (hM : 0 < M) (z : Fin g → ℂ) :
    ∃ p q : Fin g → ℤ, z - IsMvpolyPolyMatrixLtPred12 τ M p q ∈ IsMatrixAbsMatrixExistsPred2 τ M := by
  obtain ⟨⟨x, y⟩, rfl⟩ := surj_prop_of_matrix_lem hτ z
  exact ⟨_, _, convex_measure_mem_of_matrix_lem_8 τ hM x y⟩

private lemma convex_measure_exists_of_diff_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {M : ℕ}
    (hM : 0 < M) {H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hper : ∀ z p q, H (z + IsMvpolyPolyMatrixLtPred12 τ M p q) = H z) : ∃ c, ∀ z, H z = c := by
  have hK : IsCompact (matrixDef_132 τ ''
      (Set.Icc 0 (fun _ => (M : ℝ)) ×ˢ Set.Icc 0 (fun _ => (M : ℝ)))) :=
    (isCompact_Icc.prod isCompact_Icc).image (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  refine hH.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩)
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, q, a, b, hab, he⟩ := convex_measure_mem_of_matrix_lem hτ hM z
  have hz : H z = H (z - IsMvpolyPolyMatrixLtPred12 τ M p q) := by
    rw [← hper (z - IsMvpolyPolyMatrixLtPred12 τ M p q) p q, sub_add_cancel]
  rw [hz]
  refine hC _ ⟨(a, b), ⟨⟨fun j => (hab j).1.1, fun j => (hab j).1.2.le⟩,
    ⟨fun j => (hab j).2.1, fun j => (hab j).2.2.le⟩⟩, ?_⟩
  rw [he]
  rfl

private lemma convex_measure_eq_of_diff_lem_36 {P Q H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (h_ne_zero_hyp_604 : ∀ᵐ z, Q z ≠ 0) (h_step_hyp_424 : ∀ z, P z = H z * Q z) (v : Fin g → ℂ)
    (hper : ∀ᵐ z, P (z + v) * Q z = P z * Q (z + v)) (z : Fin g → ℂ) : H (z + v) = H z := by
  have hshift : ∀ᵐ z, Q (z + v) ≠ 0 := by
    have h0 : volume {z : Fin g → ℂ | Q z = 0} = 0 := by
      rw [ae_iff] at h_ne_zero_hyp_604
      simpa using h_ne_zero_hyp_604
    rw [ae_iff]
    have : {z : Fin g → ℂ | ¬Q (z + v) ≠ 0} = (fun z => z + v) ⁻¹' {z | Q z = 0} := by
      ext z
      simp
    rw [this, measure_preimage_add_right]
    exact h0
  have hae : ∀ᵐ z, H (z + v) = H z := by
    filter_upwards [h_ne_zero_hyp_604, hshift, hper] with z h1 h2 h3
    rw [h_step_hyp_424, h_step_hyp_424 z] at h3
    have h4 : (H (z + v) - H z) * (Q (z + v) * Q z) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · exact absurd h5 (mul_ne_zero h2 h1)
  have hcont : Continuous fun z => H (z + v) :=
    hH.continuous.comp (continuous_id.add continuous_const)
  exact congrFun ((hcont.ae_eq_iff_eq volume hH.continuous).1 hae) z

theorem convex_measure_eq_lem_2368 : IsAbelianHeightsEqPred928 := by
  intro hsq hquot g M hM L _ _ F _ _ ρ s τ' σ ε m hτ hε det_exists_lem_30 hsep hreg
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, hae, hper, hint⟩ :=
    hquot g M hM L F ρ s τ' σ ε m hτ hε det_exists_lem_30 hsep hreg
  obtain ⟨H, hH, h_step_hyp_424⟩ := hsq g P Q hP hQ h_ne_zero_hyp_604 hint
  obtain ⟨c, hc⟩ := convex_measure_exists_of_diff_matrix_lem hτ hM hH fun z p q =>
    convex_measure_eq_of_diff_lem_36 hH h_ne_zero_hyp_604 h_step_hyp_424 _ (hper p q) z
  refine ⟨c, ?_⟩
  filter_upwards [hae, h_ne_zero_hyp_604] with z h1 h2
  rw [h1, h_step_hyp_424 z, mul_div_assoc, div_self h2, mul_one, hc]

end Arithmetic2.AbelianHeights
