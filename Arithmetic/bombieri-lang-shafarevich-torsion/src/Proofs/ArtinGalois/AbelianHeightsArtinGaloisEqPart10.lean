module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem artin_galois_eq_of_mvpoly_poly_lem_102 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1318 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    ((aeval (IsDiffMatrixMatrixEventuallyPred hM ρ) P : mvpolyPolyDef_804 hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM))) P := by
  change (mvpolyPolyDef_804 hM ρ).val (aeval (IsDiffMatrixMatrixEventuallyPred hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem artin_galois_eq_of_mvpoly_poly_lem_14 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (h0 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0) {P : MvPolynomial (CoreArithmeticNs3768 g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (IsMatrixLinearLtPred38 hM)) ^ e *
      ((aeval (IsDiffMatrixMatrixEventuallyPred hM ρ) P : mvpolyPolyDef_804 hM ρ) : F) := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1318, ← artin_galois_eq_of_mvpoly_poly_lem_102 hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem schemes_curves_eq_of_mvpoly_poly_lem_160 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (IsDiffMatrixMatrixEventuallyPred hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (mvpolyPolyDef_804 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem artin_galois_eq_lem_7504 : IsPolynomialRingsEqPred302 := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB h_le_hyp_9082 h_eq_hyp_7468 hyb h0 hx
  classical
  have h_step_hyp_12108 := artin_galois_eq_of_mvpoly_poly_lem_14 hM ρ h0 hA
  have hBe := artin_galois_eq_of_mvpoly_poly_lem_14 hM ρ h0 hB
  have ha : (aeval (IsDiffMatrixMatrixEventuallyPred hM ρ) A : mvpolyPolyDef_804 hM ρ) ≠ 0 := by
    intro h
    apply h_le_hyp_9082
    rw [h_step_hyp_12108, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (IsDiffMatrixMatrixEventuallyPred hM ρ) B : mvpolyPolyDef_804 hM ρ) ≠ 0 := by
    intro h
    apply h_eq_hyp_7468
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (IsDiffMatrixMatrixEventuallyPred hM ρ) : Finset (mvpolyPolyDef_804 hM ρ)) :
        Set (mvpolyPolyDef_804 hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact schemes_curves_eq_of_mvpoly_poly_lem_160 hM ρ
  obtain ⟨m, h_step_hyp_46074, hcoeff⟩ := hTop L (mvpolyPolyDef_804 hM ρ) g _ hS x
    (aeval (IsDiffMatrixMatrixEventuallyPred hM ρ) B /
      (aeval (IsDiffMatrixMatrixEventuallyPred hM ρ) A * algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, h_step_hyp_46074, ?_⟩
  have hcoe : ((algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2) : mvpolyPolyDef_804 hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, h_step_hyp_12108, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end Arithmetic2.AbelianHeights
