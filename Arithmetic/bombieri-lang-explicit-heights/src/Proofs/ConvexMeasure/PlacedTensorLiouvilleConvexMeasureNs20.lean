module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
import Proofs.MatrixLinear.PlacedTensorLiouvilleAbsExists108
import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasureLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

structure ConvexMeasureNs20 (M : ConvexMeasureNs826.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs z z'
  int : ConvexMeasureNs836 z R
namespace ConvexMeasureNs20
variable (c : ConvexMeasureNs20 M)
theorem convex_measure_eq_lem_2568 : ConvexMeasureNs836 c.z' c.R := ConvexMeasureNs1074.convex_measure_eq_lem_2800 c.matrix_linear_eq_lem_3368 c.int
theorem convex_measure_eq_zero_lem_706 (n : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.matrix_linear_eq_lem_3368.smul n
def smul (n : ℕ) : ConvexMeasureNs20 M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.convex_measure_eq_zero_lem_706 n, c.int.smul n⟩
def convexMeasureDef_810 (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ sum_eq_of_has_deriv_lem fun _ => c.z.step m) ⊔ sum_eq_of_has_deriv_lem fun _ => c.z.step (m + 1)) ⊓ sum_eq_of_has_deriv_lem fun _ => c.z'.step (-m)
private theorem mono_eq_lem_48 : ConvexMeasureNs1074.ConvexMeasureNs98 c.z c.z' c.R (ConvexMeasureNs1074.convex_measure_exists_lem_208 c.matrix_linear_eq_lem_3368 c.int).choose :=
  (ConvexMeasureNs1074.convex_measure_exists_lem_208 c.matrix_linear_eq_lem_3368 c.int).choose_spec
theorem mono_eq_lem_50 (ι : Type) [Fintype ι] : Monotone (c.convexMeasureDef_810 ι) := ConvexMeasureNs1074.matrix_linear_mem_of_mvpoly_poly_lem_184
theorem convex_measure_eq_lem_7348 (ι : Type) [Fintype ι] (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (c.convexMeasureDef_810 ι S) = ConvexMeasureNs826.matrixLinearDef_900 S := c.mono_eq_lem_48.matrix_linear_eq_lem_8036 S
theorem convex_measure_eq_lem_4608 (ι : Type) [Fintype ι] : c.convexMeasureDef_810 ι ⊤ = ⊤ := c.mono_eq_lem_48.convex_measure_eq_lem_4392
theorem matrix_le_lem_14 (ι : Type) [Fintype ι] : c.convexMeasureDef_810 ι ⊥ = ⊥ := c.mono_eq_lem_48.matrix_eq_lem_420
theorem convex_measure_le_of_matrix_lem_24 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.convexMeasureDef_810 ι A).map t ≤ c.convexMeasureDef_810 κ (A.map t) := c.mono_eq_lem_48.matrix_linear_le_of_matrix_lem_62 t A
theorem convex_measure_le_of_matrix_lem_32 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.convexMeasureDef_810 ι (B.tensorLiouvilleDef_10 t) ≤ (c.convexMeasureDef_810 κ B).tensorLiouvilleDef_10 t := c.mono_eq_lem_48.matrix_linear_le_of_matrix_lem_34 t B
theorem convex_measure_eq_lem_606 {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.convexMeasureDef_810 (ι ⊕ κ) (A.convex_measure_eq_lem_4092 B) = (c.convexMeasureDef_810 ι A).convex_measure_eq_lem_4092 (c.convexMeasureDef_810 κ B) := c.mono_eq_lem_48.matrix_linear_eq_lem_10316 A B
def core_arithmetic_le_of_poly_lem_2 : ConvexMeasureNs826.ConvexMeasureNs2184 M M where
  matrixLinearDef_1292 ι _ := ⟨c.convexMeasureDef_810 ι, c.mono_eq_lem_50 ι⟩
  matrix_linear_eq_lem_8036 ι _ := c.convex_measure_eq_lem_7348 ι
  convex_measure_eq_lem_4392 ι _ := c.convex_measure_eq_lem_4608 ι
  map_le := c.convex_measure_le_of_matrix_lem_24
  le_comap := c.convex_measure_le_of_matrix_lem_32
  matrix_linear_eq_lem_10316 := c.convex_measure_eq_lem_606
theorem convex_measure_eq_lem_4312 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' (c.convexMeasureDef_810 Unit S) := c.mono_eq_lem_48.matrix_linear_eq_lem_6690 S
theorem convex_measure_eq_lem_7164 {S : M.Sub Unit} (h : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S) : c.convexMeasureDef_810 Unit S = S := c.mono_eq_lem_48.matrix_linear_eq_lem_11024 h
theorem convex_measure_eq_lem_5296 (x : M.F) : tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) c.z = tensorLiouvilleDef_126 x c.z := by
  have law : FilteredRingGrading.complex_analytic_eq_lem_698 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) c.z = FilteredRingGrading.complex_analytic_eq_lem_698 x c.z := FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b =>
    (FilteredRingGrading.tendsto_eq_lem_66 x c.z a b).trans (c.mono_eq_lem_48.matrix_linear_prop_lem_1470 (x.step a) b).symm
  rw [FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.integral_eq_lem_164, law]
end ConvexMeasureNs20

theorem ConvexMeasureNs20.convex_measure_eq_lem_58 (c : ConvexMeasureNs20 M) : ∃ π : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, CoreArithmeticNs170.Sub.matrixLinearDef_58 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, CoreArithmeticNs170.Sub.matrixLinearDef_58 (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, CoreArithmeticNs170.Sub.matrixLinearDef_58 (π i) ⊤) ∧
    ∀ S : M.Sub Unit, FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S ↔ ∀ m, S.matrixLinearDef_58 (π m) ≤ S :=
  have h := c.mono_eq_lem_48
  ⟨ConvexMeasureNs1074.abelianHeightsDef_4 _, h.convex_measure_eq_zero_lem_588, fun _ _ => h.abs_sum_eq_zero_lem_16, h.sum_le_lem_734, h.convex_measure_eq_lem_4258, h.convex_measure_le_lem_3308, h.convex_measure_iff_lem_142,
    h.convex_measure_iff_lem_22⟩
theorem convex_measure_le_lem_4344 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : ConvexMeasureNs20 M, c.R = R ∧ c.z = convex_measure_eq_lem_3002 R ((δ⁻¹ • n).convex_measure_eq_lem_126 θ) ∧
      (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 n n' S → FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := ConvexMeasureNs1074.core_arithmetic_eq_lem_16366 (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (ConvexMeasureNs1074.core_arithmetic_lt_lem_200 pos) (ConvexMeasureNs1074.core_arithmetic_lt_lem_336 pos), eq ▸ convex_measure_eq_lem_1544 R _⟩, rfl, eq,
    fun _ => h.convex_measure_prop_lem_1284 _ (ConvexMeasureNs1074.core_arithmetic_lt_lem_200 pos) (ConvexMeasureNs1074.core_arithmetic_lt_lem_336 pos), fun _ => ConvexMeasureNs1074.core_arithmetic_prop_lem_2438 pos n'⟩
theorem convex_measure_eq_lem_7418 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : ConvexMeasureNs20 M, c.R = R ∧ c.z = convex_measure_eq_lem_3002 R ((δ⁻¹ • n).convex_measure_eq_lem_126 θ) ∧
      ∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 n n' S → FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S :=
  (convex_measure_le_lem_4344 h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end ConvexMeasureNs2026
namespace MatrixLinearNs370
export ConvexMeasureNs2026 (ConvexMeasureNs20)
end MatrixLinearNs370
end PlacedTensorLiouville
