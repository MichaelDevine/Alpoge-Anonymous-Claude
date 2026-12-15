module
public import Proofs.PolynomialRings.MatrixLinearNs24MvpolyPolyPred210

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

private theorem matrix_linear_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {B R σ : Type} [CommRing B]
    [CommRing R] [CharP R p] [Fintype σ] [DecidableEq σ] (h_step_hyp_46816 : IsPrimeEqZeroPred2) {f : σ → B} {W : B}
    (F : SchemesCurvesNs160 ℤ f W) (π : B →+* R) {δ : B → R} (hδ : CoreArithmeticNs1076 p π 1 δ) (hW : IsUnit (π W))
    (t : σ → R) : ∃ δ' : B → R, CoreArithmeticNs1076 p π 1 δ' ∧ ∀ i, δ' (f i) = t i := by
  obtain ⟨hb, core_arithmetic_le_lem_6836, hbf, hpf, -⟩ := h_step_hyp_46816 p B R σ f W F π δ hδ
  have hu := hW.pow p
  refine ⟨fun b => ↑hu.unit⁻¹ * (F.sumDef_594 p π δ b + ∑ i, t i * F.schemesCurvesDef_286 p π i b), ?_,
    fun j => ?_⟩
  · convert (hb.add (CoreArithmeticNs1076.core_arithmetic_prop_lem_8 Finset.univ t (fun _ => 0) _ fun i _ => core_arithmetic_le_lem_6836 i)).sum_mem_lem_8
      (↑hu.unit⁻¹ : R) using 1
    rw [Finset.sum_eq_zero fun i _ => mul_zero (t i), add_zero, hu.val_inv_mul]
  · simp only [hbf, hpf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_add]
    rw [mul_left_comm, hu.val_inv_mul, mul_one]

theorem matrix_linear_eq_lem_6010 : IsPolynomialRingsEqPred1414 := by
  intro h_step_hyp_46816 hFE hE hCF p _ k _ _ _ 𝒮 R _ _ _ M P l f Q κ hP hW hQ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.schemesCurvesDef_320.injective p
  obtain ⟨δ₀, h_step_hyp_18264, ϖ, hδ₀, hϖ, hPl⟩ := hP
  rw [hPl l f]
  refine hCF k R 𝒮.Coord _ _ fun t => ?_
  obtain ⟨δ, hδ, h_step_hyp_30036⟩ := matrix_linear_eq_of_prime_lem_4 h_step_hyp_46816 (M.schemesCurvesDef_726 f) M.schemesCurvesDef_320.base hδ₀
    (by rwa [M.prop_fld_1670]) fun i => algebraMap k R (t i)
  obtain ⟨h_step_hyp_49572, h_irred_hyp⟩ := hFE p _ _ _ _ _ _ _ _ M.schemesCurvesDef_320 1 δ hδ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hE p 𝒮.dim 𝒮.order 𝒮.polynomialRingsDef_1236 𝒮.rank _ _ _ _ _ _ _ _ _ _ _ _ M.schemesCurvesDef_320 M.schemesCurvesDef_320
    (.core_arithmetic_eq_lem_114 _) M.schemesCurvesDef_750 M.schemesCurvesDef_750 1 1 _ _ (M.schemesCurvesDef_726 f) δ₀ (h_step_hyp_18264 f) (ϖ f) δ h_step_hyp_49572 l.1 l.2
    M.matrix_linear_prop_lem_2332 ⟨fun _ => (one_smul _ _).symm, fun _ _ => by
      rw [SchemesCurvesNs262.SchemesCurvesNs576.matrix_eq_lem_2396, one_mul]; rfl⟩ hδ₀
    (hϖ f) (by rwa [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, RingHom.id_comp]) h_irred_hyp.core_arithmetic_eq_lem_114
  have hq := hQ δ h_step_hyp_49572 hδ h_irred_hyp
  simp only [h_step_hyp_30036] at hq matrix_linear_eq_of_mvpoly_poly_lem_12
  simp only [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, one_pow, one_mul, Matrix.det_one, RingHom.id_apply,
    M.prop_fld_1670] at matrix_linear_eq_of_mvpoly_poly_lem_12
  rw [hq, eval_mul, eval_C, mul_assoc, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
  rfl

end Arithmetic2.AbelianHeights.MatrixLinearNs24
