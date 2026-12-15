import Proofs.CoreArithmetic.RCoreArithmeticEqPart4
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.MatrixLinear.RCoreArithmeticEq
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
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {B₀ : MatrixLinearNs718 D.L D.y₀}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
end
section
variable (h : ConvexMeasureNs1758 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : MatrixLinearNs2040 l τ B₀ p b 𝒥 C)
  (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l))
include hB
include P hy
end
theorem core_arithmetic_eq_lem_22844 (k : ArtinGaloisStruct496) (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (nu : MatrixLinearNs1174) (core_arithmetic_eq_lem_10620 : MatrixLinearNs1074) (mvpolyPolyDef_976 : MatrixLinearNs180) (sp : MatrixLinearNs822) (mvpolyPolyDef_720 : MatrixLinearNs1016) (combinatoricsGraphDef_234 : MatrixLinearNs700) : MatrixLinearNs1676.MatrixLinearNs294 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, artin_galois_prop_lem_1672 h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 matrix_linear_eq_lem_12938 x hx => ?_⟩
    replace h := core_arithmetic_eq_lem_438 h (Nat.le_add_right B (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs)
    have linear_recurrence_eq_lem_486 : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (B + (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := CombinatoricsGraphNs1064.P.matrixDef_10 (D := D)
    obtain ⟨C', P⟩ := matrix_linear_exists_of_det_norm_lem h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (matrix_linear_exists_lem_888 mvpolyPolyDef_720 combinatoricsGraphDef_234 n g q).matrix_linear_eq_lem_66 D l r τ _ n1 s1 linear_recurrence_eq_lem_486 h x hx
    obtain ⟨_, _, _, -, t⟩ := (matrix_linear_mem_lem_1002 matrix_linear_exists_lem_470 nu core_arithmetic_eq_lem_10620 mvpolyPolyDef_976 sp n g q).matrix_linear_eq_lem_66 D l r τ _ n1 s1 linear_recurrence_eq_lem_486 h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact sum_eq_lem_4 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, matrix_linear_eq_lem_12938⟩ hx⟩
end PureShimura.CoreArithmeticNs3740.R
