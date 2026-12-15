import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearNs1018
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ : matrixLinearDef_768 D.n} {l t : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {B k Y : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
def PolynomialRingsNs258 : Prop := IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 40)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X _ t => ∀ Γ Y B, ConvexMeasureCellNs8 D Γ Y → ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, SchemesCurvesNs922 D B (t i) l → (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).Nonempty ∧ (∃ γ ∈ Γ, matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, SchemesCurvesNs922 D B (t i) (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹)
theorem PolynomialRingsNs258.core_arithmetic_eq_lem_15082 : PolynomialRingsNs258  → IsAbsExistsPred366  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance PolynomialRingsNs258.coe : Coe (PolynomialRingsNs258 ) (IsAbsExistsPred366 ) := ⟨PolynomialRingsNs258.core_arithmetic_eq_lem_15082⟩
theorem polynomial_rings_eq_lem_4512 (gp : IsPolynomialRingsIffPred) (sum_eq_lem_2258 : IsCoprimeMemPred4) (card_le_of_mvpoly_poly_lem_20 : MatrixLinearNs1592) (core_arithmetic_eq_lem_10090 : MatrixLinearNs1016) (matrix_linear_eq_lem_3886 : MatrixLinearNs2184) : PolynomialRingsNs258 := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := matrix_linear_eq_lem_3886 D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := core_arithmetic_eq_lem_10090 n, card_le_of_mvpoly_poly_lem_20 n
  obtain ⟨c, hc⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, mvpolyPolyDef_720, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, linear_recurrence_eq_lem_486, -, k⟩ := k i
  obtain ⟨core_arithmetic_le_lem_4728, -, core_arithmetic_le_lem_2850⟩ := k B l m
  have x : ∃ x, x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := m.elim fun α a => ⟨coreArithmeticDef_224 α (coreArithmeticDef_224 ι y₀), a.1.1.2.2.2 _ mvpolyPolyDef_720.1, by
    change coreArithmeticDef_224 _ _ = _
    rw [← matrix_linear_eq_of_matrix_lem_776 l, a.2, matrix_linear_eq_of_matrix_lem_776, linear_recurrence_eq_lem_486]⟩
  obtain ⟨y₁, core_arithmetic_le_lem_1694, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 x.choose_spec
  obtain ⟨γ, g, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := s2 l y₁ core_arithmetic_le_lem_4728 (matrix_linear_eq_lem_4126 core_arithmetic_le_lem_2850 (by omega)) core_arithmetic_le_lem_1694.2 (matrix_linear_le_lem_1340 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, witt_subspace_eq_lem_336, by rw [← core_arithmetic_exists_lem_182, mul_assoc, (matrix_linear_mem_lem_2120 γ).1, mul_one]⟩⟩,
    fun γ g => matrix_linear_eq_lem_13144 gp sum_eq_lem_2258 s (L.1 g) m⟩
variable (D Γ)
variable {D Γ}
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
