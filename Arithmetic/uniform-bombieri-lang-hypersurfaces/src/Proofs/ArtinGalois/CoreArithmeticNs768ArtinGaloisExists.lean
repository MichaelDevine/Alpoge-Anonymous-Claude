import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.PolynomialRings.CoreArithmeticNs768PolynomialRings1956
set_option autoImplicit false

noncomputable section
namespace UniformBounds.CoreArithmeticNs768
open IntermediateField ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Set

theorem artin_galois_exists_lem_598 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (eta : UniformBounds.IsPolyEqPred8) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (norm_integral_eq_of_measurable_lem : UniformBounds.MatrixLinearNs2598) : UniformBounds.IsTotDegExistsPred4 := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g polynomial_rings_iff_lem_218 matrixDef_332 al M0 matrixLinearDef_936 hw hg
  have coreArithmeticDef_926 : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have artinGaloisDef_710 : ArtinGaloisNs k K := polynomial_rings_prop_lem_1956 x polynomial_rings_iff_lem_218.fg
  obtain ⟨z₀, b₀⟩ := matrix_linear_eq_of_mvpoly_poly_lem K polynomial_rings_iff_lem_218.tb
  obtain ⟨D₀, f₀, -⟩ := (matrixLinearDef_1116 k K artinGaloisDef_710 σ z₀ b₀).1
  have c0 : IsDerivExistsPred14 D (algebraMap K L ∘ z₀) ≠ 0 := ((matrixLinearDef_1116 k L polynomial_rings_iff_lem_218.fg σ _ (up b₀)).2 z D polynomial_rings_iff_lem_218).1
  obtain ⟨e, e0, N, MatrixLinearNs996, hN⟩ := norm_integral_eq_of_measurable_lem K L al _ (div_ne_zero matrixLinearDef_936 (pow_ne_zero M c0))
  refine (matrix_linear_mem_of_mvpoly_poly_lem_134 k K artinGaloisDef_710 σ z₀ D₀ f₀ κ x).2 matrixDef_332 (M * e) (mul_pos M0 e0) N MatrixLinearNs996 fun h_step_hyp_54108 IsConvexMeasureLePred102 => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L h_step_hyp_54108 x
  rcases val_iff_lem_404 k K artinGaloisDef_710 σ z₀ D₀ f₀ h_step_hyp_54108 IsConvexMeasureLePred102 with a | ⟨u, i, val_iff_lem_160, un⟩
  · obtain ⟨b, hb⟩ := h_step_hyp_54108.valuation_surjective (max 1 (h_step_hyp_54108.valuation N * ht x h_step_hyp_54108))
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := a b
    exact ⟨u, u1, mvpoly_poly_eq_lem (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans core_arithmetic_eq_lem_20322)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = h_step_hyp_54108 →
      O.valuation (g / IsDerivExistsPred14 D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (IsDerivExistsPred14 D₀ u ^ M / h)) := fun O o => by
    have matrixLinearDef_724 : IsMvpolyPolyValNeZeroPred k O (algebraMap K L ∘ u) i := ⟨up val_iff_lem_160.1, mvpoly_poly_val_lt_lem_4 o val_iff_lem_160.2.1, fun P p0 p1 => matrix_linear_le_lem_506 o (val_iff_lem_160.2.2 P p0 p1)⟩
    obtain ⟨h_step_hyp_7702, -, -, -, matrix_linear_eq_lem_8048, -⟩ := val_abs_ne_zero_lem_4 k L polynomial_rings_iff_lem_218.fg σ O _ i matrixLinearDef_724
    obtain ⟨y, prodDef_40, hy⟩ := hg O h_step_hyp_7702
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := matrixLinearDef_1116 k L polynomial_rings_iff_lem_218.fg σ _ matrixLinearDef_724.1
    obtain ⟨D₁, f₁, -⟩ := (matrixLinearDef_1116 k K artinGaloisDef_710 σ u val_iff_lem_160.1).1
    rw [(ch z D polynomial_rings_iff_lem_218).2 D₂ f₂ y, polynomial_rings_eq_lem_2236 b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine primeCardDef hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, measurableDef_2⟩ := hw l
      refine (matrix_det_le_of_prod_lem y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := separable_eq_lem_16 (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := separable_eq_lem_16 (D₁ (τ b))
      have k₁ := deriv_sum_eq_of_coeff_lem k K artinGaloisDef_710 σ h_step_hyp_54108 u i δ₁ val_iff_lem_160 un fun a m _ => by
        rw [r₁]
        exact core_arithmetic_prop_of_tendsto_lem_2 f₁.dual h_step_hyp_54108 _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (measurableDef_2 O h_step_hyp_7702.2 c) ?_ (y b) (t.ge trivial) (prodDef_40 b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, tensor_liouville_le_lem_2 val_iff_lem_160.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (convex_measure_mem_lem_12 o).2 (k₁ a trivial ((convex_measure_mem_lem_12 o).1 m))
    · exact artin_galois_exists_lem_16 o un.2.2 c ((matrix_linear_eq_lem_8048 D₂ f₂ y).2 prodDef_40)
  have fin := hN h_step_hyp_54108 _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (val_abs_ne_zero_lem_4 k K artinGaloisDef_710 σ h_step_hyp_54108 u i val_iff_lem_160).2.1, IsCoreArithmeticEqPred2 e0 (le_max_left _ _) fin⟩

end UniformBounds.CoreArithmeticNs768
