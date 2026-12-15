import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.MatrixLinearNs746MatrixLinearLe

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.all false
noncomputable section
namespace MixedShimura.MatrixLinearNs746
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.ConvexMeasureNs386
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm matrixDef_792 matrixDef_106)
open MatrixLinearNs2372.MatrixLinearNs1428 (mvpolyPolySuppDef_10 sym)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 absDef_574 MatrixLinearNs2262 MatrixLinearNs1734 matrix_linear_eq_lem_9940)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {χ χ' : IsPolynomialRingsEqPred490 n ℚ} {φ φ' : IsPolynomialRingsEqPred490 n ℂ → ℂ}
variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include artinGaloisDef_260 h₀
variable {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38)
include a x
omit h₀ in
theorem _root_.WittSubspaceNs918.core_arithmetic_eq_lem_3772 {inf_place_fld_8 : ℕ} : WittSubspaceNs918.IsMatrixExistsPred140 inf_place_fld_8 := fun g M _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, h_step_hyp_40694⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → IsPolynomialRingsEqPred490 n ℚ, (∀ i, ArtinGaloisNs636 D μ₀ (χ i) fun μ => CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (ArtinGaloisNs636.prod_eq_lem_2 (polynomial_rings_eq_lem_3322 artinGaloisDef_260 h₀ e a x M) (𝒟.α i.1) _).mul (polynomial_rings_eq_lem_4012 artinGaloisDef_260 h₀ e a x (b.artin_galois_prop_lem_1672 i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.val_fld_388 g r).2.2.1 𝔲 _).1 ((e.IsMatrixSumEqPred2.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => convex_measure_eq_lem_1498 e v y
    simp only [matrix_eq_lem_1438, matrix_linear_eq_lem_12174, q, core_arithmetic_eq_lem_17528] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (ArtinGaloisNs636.core_arithmetic_prop_lem_8 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (ArtinGaloisNs636.c _).mul (ArtinGaloisNs636.prod_eq_lem_2 G β β.support)).computable_eq_lem_4 artinGaloisDef_260 h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], h_step_hyp_40694⟩
end MixedShimura.MatrixLinearNs746
end
