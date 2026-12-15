import Proofs.PolynomialRings.ArtinGaloisNs78PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.MatrixLinearNs746 MixedShimura.ConvexMeasureNs386 MixedShimura.CoreArithmeticNs3622 MvPolynomial
open OptimalSubvarieties (matrixLinearDef_1370 matrixMatrixDef_14)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {χ χ' : IsPolynomialRingsEqPred490 n ℚ} {φ φ' : IsPolynomialRingsEqPred490 n ℂ → ℂ} {Γ : Subgroup (matrixLinearDef_768 n)}

variable (a : CoreArithmeticStruct268) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
include a artinGaloisDef_260 h₀
theorem matrixLinearDef_1116 {q s M Λ} (norm_sum_eq_lem_28 : ArtinGaloisNs2462 e q s) (lw : Lw e M Λ Γ) (m : ℕ) (h : PolynomialRingsNs442 D μ₀ χ φ)
    (law : ∀ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∀ δ ∈ Λ, OptimalSubvarieties.MatrixLinearNs1276 β ∧ PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ ∧ ∀ μ, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ = matrix_linear_eq_lem_120 β δ (e.σ μ') →
      φ μ = ((MatrixLinearNs2372.den β.1 (e.σ μ').1).det * B.D.detDef_26 (IsAbsPropPred2 B.D δ) (e.σ μ').2 ^ q) ^ m * φ μ')
    (IsMvpolyPolyCardExistsPred10 : ∀ A : ℝ, ∃ C : ℝ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (∀ i j, |(matrixLinearDef_1370 (e.σ μ).1 i j).im| ≤ A) →
      ‖φ μ‖ ^ 2 * (detDef_12 (e.σ μ).1 * matrixMatrixDef_4 B.D (e.σ μ).2 ^ q) ^ m ≤ C) (mvpolyPolyIdealDef_138 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, 0 < detDef_12 (e.σ μ).1 * matrixMatrixDef_4 B.D (e.σ μ).2 ^ q) :
    ∃ f, IsForm D μ₀ Γ (q * m) χ f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = φ μ / schemesCurvesDef_666 s (of F) ^ m := by
  obtain ⟨f, p⟩ := h.ho
  have core_arithmetic_iff_lem_206 : ∀ {b}, IsMatrixLinearEqPred634 D μ₀ b → ∀ μ, μ = matrixMatrixDef_14 b *ᵥ matrixMatrixDef_14 b⁻¹ *ᵥ μ := fun h μ => by rw [mulVec_mulVec, (matrix_eq_lem_588 h).2, one_mulVec]
  refine ⟨fun F => f F / schemesCurvesDef_666 s F ^ m, ⟨fun F ⟨μ, c⟩ => ((p μ F c).1.fun_div ((polynomial_rings_eq_of_mvpoly_poly_lem_866 s F).fun_pow m)
    (pow_ne_zero m (norm_sum_eq_lem_28.ne μ F c))).analyticWithinAt, fun μ F c u d => ?_, fun γ hγ μ F c => ?_, fun t b μ F c => ?_, fun μ F c => ?_⟩,
    fun μ F c => congrArg (· / schemesCurvesDef_666 s (of F) ^ m) (p μ F c).2⟩
  · change f (of F * u :) / schemesCurvesDef_666 s (of F * u) ^ m * _ = f F / schemesCurvesDef_666 s (of F) ^ m
    rw [norm_sum_eq_lem_28.wt, (p μ F c).2, (p μ (of F * u :) ⟨c.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans c.2.2⟩).2, mul_pow,
      ← pow_mul, div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ (pow_ne_zero _ d)]
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, c.2.1, Matrix.neg_mul]
  · obtain ⟨b, β, hβ, δ, hδ, ha, hr⟩ := lw γ hγ
    obtain ⟨tensorLiouvilleDef_126, ia, l⟩ := law β hβ δ hδ
    have c' := matrix_linear_exists_lem (matrix_eq_lem_588 b) c (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ ⟨_, b⟩ c.1)
    have k := core_arithmetic_iff_lem_206 b μ
    generalize matrixMatrixDef_14 (γ.1.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ μ = μ' at c' k
    rw [show matrixMatrixDef_14 (γ.1.map (Int.cast : ℤ → ℝ)) = γ.1.map Int.cast from Matrix.ext fun _ _ => ofReal_intCast _] at c' k
    obtain ⟨y, z⟩ := norm_sum_eq_lem_28.law μ F c γ β δ tensorLiouvilleDef_126 ia ha hr μ' c'.1 k
    have n0 := norm_sum_eq_lem_28.ne μ F c
    change f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :) / schemesCurvesDef_666 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) ^ m = f F / schemesCurvesDef_666 s (of F) ^ m
    rw [mul_assoc] at z
    rw [(p _ _ c').2, (p μ F c).2, l μ μ' c'.1 y, ← z, mul_pow (schemesCurvesDef_666 _ _), mul_comm (_ ^ m) (φ μ'),
      mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul (z ▸ n0)))]
  · change f ((1 + ad D.L ℂ t)ᵀ * of F :) / schemesCurvesDef_666 s ((1 + ad D.L ℂ t)ᵀ * of F) ^ m = _ * (f F / schemesCurvesDef_666 s (of F) ^ m)
    rw [norm_sum_eq_lem_28.idx μ F c t b, (p μ F c).2, ← mul_div_assoc, ← h.primeDef_258 t b μ c.1,
      (p _ _ (matrix_linear_exists_lem (matrix_linear_eq_zero_lem_508 b) c (((artinGaloisDef_260 n D μ₀ h₀).2.1 μ c.1).1 _ ((G D ℂ 2).neg_mem b)))).2]
  · obtain ⟨C, b⟩ := IsMvpolyPolyCardExistsPred10 (∑ i, ∑ j, |(matrixLinearDef_1370 (e.σ μ).1 i j).im|)
    refine ⟨1 + C / (‖schemesCurvesDef_666 s (of F)‖ ^ 2 * (detDef_12 (e.σ μ).1 * matrixMatrixDef_4 B.D (e.σ μ).2 ^ q)) ^ m, fun t ht => ?_⟩
    have c' := matrix_linear_exists_lem (matrix_eq_lem_588 ht) c (polynomial_rings_exists_lem_388 artinGaloisDef_260 h₀ ⟨_, ht⟩ c.1)
    replace b := b _ c'.1 fun i j => (congrArg _ (congrFun (congrFun (matrix_linear_mem_lem_2748 e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166
      ((artinGaloisDef_260 n D μ₀ h₀).1 _ _ ht ht).2 c.1) i) j)).trans_le (abs_le_lem_1718 (fun i j => abs_nonneg (matrixLinearDef_1370 (e.σ μ).1 i j).im) i j)
    have n0 := norm_pos_iff.2 (norm_sum_eq_lem_28.ne _ _ c')
    have p0 := mvpolyPolyIdealDef_138 _ c'.1
    rw [← norm_sum_eq_lem_28.nm μ F c t ht _ c'.1 (core_arithmetic_iff_lem_206 ht μ)]
    refine card_abs_le_lem_130 ?_
    change ‖f ((t.map ofReal)ᵀ * of F :) / schemesCurvesDef_666 s ((t.map ofReal)ᵀ * of F) ^ m‖ ^ 2 ≤ _
    rw [show f ((t.map ofReal)ᵀ * of F :) = _ from (p _ _ c').2, norm_div, norm_pow, div_pow, mul_pow (_ ^ 2), pow_right_comm,
      ← mul_div_mul_right _ _ (pow_pos p0 m).ne']
    exact div_le_div_of_nonneg_right b (mul_pos (pow_pos (pow_pos n0 2) m) (pow_pos p0 m)).le
end MixedShimuraBounds.ArtinGaloisNs78
