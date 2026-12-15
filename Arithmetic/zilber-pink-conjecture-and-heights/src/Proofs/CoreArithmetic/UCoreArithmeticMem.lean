import Proofs.MatrixLinear.UMatrixLinearNs1324
import Proofs.CombinatoricsGraph.UMatrixEq926
import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs2372AbsLeMatrixPart2

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3
set_option pp.maxSteps 90
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix Complex
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 toR PolynomialRingsNs660 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568 matrixMatrixDef_250 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 SchemesCurvesNs450 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (core_arithmetic_mem_lem_812)
open R (contDef_18 complex_analytic_eq_lem_734)
open H (artinGaloisDef_260 IsArtinGaloisLtPred22 G IsCoreArithmeticExistsPred90 prod_eq_lem_152 combinatorics_graph_le_lem_2564 combinatorics_graph_ne_zero_lem_238)
open N (IsTensorLiouvilleMemPred2)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556 polynomial_rings_eq_lem_90)
open scoped N.CoreArithmeticNs3758
variable {D : PolynomialRingsNs280} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {𝒥 f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
  {Γ : Subgroup (matrixLinearDef_768 D.n)} {S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ}

theorem core_arithmetic_mem_lem_652 {n : ℕ} (v : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_224 1 v = v := (congrArg (· *ᵥ v) L.matrix_eq_lem_870).trans (one_mulVec v)
theorem val_lt_lem_18 (m : y ∈ D.X) : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) := ⟨m, core_arithmetic_mem_lem_652 y⟩
theorem core_arithmetic_eq_lem_310 {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) (c : ℂ) (n : ℕ) : ‖c‖ * ‖v‖ ^ n ≤ ‖fun i => c * v i ^ n‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => ‖v i‖
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [norm_mul, norm_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem core_arithmetic_eq_lem_23796 {l : CoreArithmeticNs1920 D.n ℚ} {B' : ℕ} (h : ConvexMeasureNs1758 D l r τ B q) (a : B ≤ B') : ConvexMeasureNs1758 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_4126 h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.cen.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.mvpoly_poly_tot_deg_le_lem_20 y m v e).imp_right fun b z => (b z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_le_lem_2120 m.1 v))⟩
theorem core_arithmetic_eq_lem_19992 {Γ' : Subgroup (matrixLinearDef_768 D.n)} {Y' : ℕ} (L : ConvexMeasureCellNs8 D Γ Y) (L' : ConvexMeasureCellNs8 D Γ' Y') : ConvexMeasureCellNs8 D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem polynomial_rings_prop_lem_952 (poly_prop_of_coeff_lem_4 : MatrixLinearNs2372.IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) : MatrixLinearNs2372.IsMatrixLinearExistsPred50 := MatrixLinearNs2372.core_arithmetic_eq_lem_12652 poly_prop_of_coeff_lem_4 matrix_linear_exists_lem_470 MatrixLinearNs2372.matrix_linear_le_lem_136
theorem core_arithmetic_mem_lem_1116 (up : IsMatrixLinearExistsPred414) (s : IsPolynomialRingsNeZeroPred D) (h : ConvexMeasureNs1758 D 1 r τ B q) {N : ℕ} (n : 0 < N) : ∃ Γ Y, ConvexMeasureCellNs8 D Γ Y ∧ ∀ γ ∈ Γ, ∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
    MatrixLinearNs2372.TensorLiouvilleNs68 N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction γ y) = MatrixLinearNs2372.arithmeticAction δ.1 (τ y) := by
  obtain ⟨c, up⟩ := up D.n g q
  have l : B ≤ B + (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := Nat.le_add_right _ _
  exact (up D 1 r τ (B + (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) le_rfl s ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (Nat.le_add_left _ _))) (core_arithmetic_eq_lem_23796 h l) rfl N n).imp fun _ a => ⟨_, a⟩

variable (h : ConvexMeasureNs1758 D 1 r τ B q)
include h
theorem core_arithmetic_eq_lem_3370 (m : y ∈ D.X) : τ y ∈ absDef_314 g := R.sumDef_8 h (val_lt_lem_18 m)
variable (mvpolyPolyDef_720 : CoreArithmeticNs1748 D 1 τ p b 𝒥)
include mvpolyPolyDef_720
theorem core_arithmetic_mem_lem_718 {u : ArtinGaloisNs1088 g → ℂ} (a : MatrixLinearNs2372.IsDiffOnDiffMatrixMemPred u) : D.ComplexAnalyticNs154 fun y => u (τ y) := by
  choose f f1 f2 using mvpolyPolyDef_720.artin_galois_prop_lem_1672.2
  choose φ p1 p2 using f1
  have e : ∀ y ∈ D.X, τ y = of fun i j => φ i j (D.co D.y₀ y) := fun y m => Matrix.ext fun i j => (f2 i j y (val_lt_lem_18 m)).trans (p2 i j y m)
  exact ⟨_, DifferentiableOn.comp a (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (p1 i))
    (Set.forall_mem_image.2 fun y m => Set.mem_of_eq_of_mem (e y m).symm (core_arithmetic_eq_lem_3370 h m)), fun y m => congrArg u (e y m)⟩

end PureShimura.CoreArithmeticNs3740.U
