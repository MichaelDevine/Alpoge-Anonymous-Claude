import Proofs.CoreArithmetic.RProdLt50
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (IsCoreArithmeticEqPred2272 norm_mem_lem card_eq_lem_12 norm_lt_lem_84 mvpoly_poly_coeff_le_lem_62 det_eq_lem_358 matrix_linear_le_lem_12 E core_arithmetic_eq_lem_4392 computable_eq_lem_48)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x x' y v : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}
variable (h : ConvexMeasureNs1758 D l r τ B q)
include h
omit h in
theorem abs_eq_lem_1202 (k : ArtinGaloisStruct496) : MatrixLinearNs1986 := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (AbelianHeightsNs16.artin_galois_prop_lem_1672 D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := det_exists_lem_30 h k (IsPolynomialRingsExistsPred102 (τ y))
  have linear_recurrence_eq_lem_476 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(matrixMatrixDef_4 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.detDef_26 (tensorKronecker D y) x ^ p,
    CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem f1 b)) (core_arithmetic_lt_lem_364 _) linear_recurrence_eq_lem_476 p, fun x hx => ?_⟩
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, -, n1, polynomial_rings_not_lem_24⟩ := det_norm_le_lem h hx hy
  have sumDef_200 := (sumDef_8 h hy).2.det_pos
  have matrixLinearDef_936 := mvpolyPolySumDef hy.1
  have linear_recurrence_eq_lem_486 := norm_pos_iff.2 (linear_recurrence_eq_lem_476 x hx.1)
  replace polynomial_rings_not_lem_24 := congrArg (· ^ b) polynomial_rings_not_lem_24
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast IsCoreArithmeticExistsPred468.le, e, Real.rpow_natCast] at n1 polynomial_rings_not_lem_24
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.detDef_26 (tensorKronecker D y) x‖ ^ 2) ^ p * polynomial_rings_not_lem_24 - (‖(τ x - IsPolynomialRingsExistsPred102 (τ y)).det‖ ^ 2) ^ b * n1
variable (k : ArtinGaloisStruct496) {𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.ComplexAnalyticNs154 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
include k a
end PureShimura.CoreArithmeticNs3740.R
