module
public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private theorem aeval_eq_of_mvpoly_lem_61 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aeval_of_mvpoly_alg_hom_lem_9 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    ((aeval (auxDef_13540 hM ρ) P : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (aux_sym_5276 hM))) P := by
  change (intermediateFieldMvpolyAlgHomDef_5 hM ρ).val (aeval (auxDef_13540 hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem aeval_eq_of_mvpoly_alg_hom_lem_3 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (h0 : ρ (X (aux_sym_5276 hM)) ≠ 0) {P : MvPolynomial (aux_sym_10374 g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (aux_sym_5276 hM)) ^ e *
      ((aeval (auxDef_13540 hM ρ) P : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) := by
  rw [aeval_of_mvpoly_alg_hom_lem_9, ← aeval_eq_of_mvpoly_lem_61 hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem intermediate_field_eq_of_mvpoly_alg_hom_lem_3 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (auxDef_13540 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (intermediateFieldMvpolyAlgHomDef_5 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem aux_lem_23907 : auxDef_3120 := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB h_step_32397 h_step_42846 hyb h0 hx
  classical
  have h_step_10671 := aeval_eq_of_mvpoly_alg_hom_lem_3 hM ρ h0 hA
  have hBe := aeval_eq_of_mvpoly_alg_hom_lem_3 hM ρ h0 hB
  have ha : (aeval (auxDef_13540 hM ρ) A : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 := by
    intro h
    apply h_step_32397
    rw [h_step_10671, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (auxDef_13540 hM ρ) B : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 := by
    intro h
    apply h_step_42846
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (auxDef_13540 hM ρ) : Finset (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :
        Set (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact intermediate_field_eq_of_mvpoly_alg_hom_lem_3 hM ρ
  obtain ⟨m, h_step_40667, hcoeff⟩ := hTop L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g _ hS x
    (aeval (auxDef_13540 hM ρ) B /
      (aeval (auxDef_13540 hM ρ) A * algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, h_step_40667, ?_⟩
  have hcoe : ((algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (y b ^ 2) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, h_step_10671, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end aux_sym_5167.aux_sym_6953
