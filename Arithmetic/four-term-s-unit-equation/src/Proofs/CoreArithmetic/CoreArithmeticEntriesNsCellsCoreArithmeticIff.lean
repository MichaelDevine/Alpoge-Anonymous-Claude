module

public import Proofs.MatrixLinear.CoreArithmeticEntriesNsMatrixLinearMem
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsModuleCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
open ConvexMeasureNs2026 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {m : ℕ}

theorem core_arithmetic_iff_lem_398 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ linearRecurrenceDef T, f.1 x ∈ linearRecurrenceDef T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem matrix_linear_iff_lem_1132 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {T : M.Sub Unit} {y : M.W} :
    y ∈ linearRecurrenceDef (T.matrixLinearDef_58 f) ↔ ∃ x ∈ linearRecurrenceDef T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : CoreArithmeticNs506 M}
theorem sum_eq_zero_lem_232 (hG : G.ConvexMeasureCalculusNs m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem sum_mem_lem_84 (hG : G.ConvexMeasureCalculusNs m) (f : ℤ → K) : G.polynomial_rings_eq_lem_74 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.convex_measure_eq_lem_644 fun j => ?_
  rw [G.convex_measure_eq_lem_7614, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.matrix_linear_eq_zero_lem_1342 i j hi, _root_.smul_zero]
  · intro hj
    rw [sum_eq_zero_lem_232 hG hj, mul_zero]
theorem supp_sum_mem_lem_58 (hG : G.ConvexMeasureCalculusNs m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.toCoreArithmeticNs170.matrixLinearDef_1282 => f.1 x) ((sum_mem_lem_84 hG 1).symm.trans G.convex_measure_eq_lem_1564)
  simpa [LinearMap.sum_apply] using h
theorem matrix_linear_mem_lem_2280 (i : ℤ) (x : M.W) : (G.π i).1 x ∈ linearRecurrenceDef (G.suppSumProdDef i) :=
  matrix_linear_le_lem_818 (le_iSup₂ (f := fun l (_ : l ≥ i) => IsSubmoduleAbsExistsPred2 (G.π l)) i le_rfl) (matrix_linear_iff_lem_1132.2 ⟨x, trivial, rfl⟩)
theorem core_arithmetic_eq_zero_lem_692 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ linearRecurrenceDef (G.suppSumProdDef j)) : (G.π i).1 x = 0 := by
  have : (G.suppSumProdDef j).matrixLinearDef_58 (G.π i) ≤ ⊥ := by
    rw [G.convex_measure_lt_lem_160]
    refine iSup₂_le fun l hl => matrix_linear_iff_lem_1138 fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := matrix_linear_iff_lem_1132.1 hy
    rw [G.matrix_linear_eq_zero_lem_1342 i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from matrix_linear_le_lem_818 this (matrix_linear_iff_lem_1132.2 ⟨x, hx, rfl⟩)) ()
theorem core_arithmetic_eq_lem_6918 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step a = G.suppSumProdDef ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by positivity)]
  push_cast
  rfl
theorem core_arithmetic_mem_lem_920 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ linearRecurrenceDef ((((2 * n : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, matrix_linear_iff_lem_1232]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [core_arithmetic_eq_lem_6918 hn, this, Int.ceil_intCast]
    exact matrix_linear_mem_lem_2280 i x
theorem core_arithmetic_le_lem_650 {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ linearRecurrenceDef ((((2 * n : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at ha hx
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [core_arithmetic_eq_lem_6918 hn] at hx
    refine hi (core_arithmetic_eq_zero_lem_692 (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : CoreArithmeticNs3906 M} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m)
include hS
theorem convex_measure_eq_lem_28 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toCoreArithmeticNs506.convex_measure_eq_lem_644 fun j => S.toCoreArithmeticNs506.sum_mem_lem_186 fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.deriv_deg_exists_of_mvpoly_poly_lem, mul_assoc, S.matrix_linear_eq_zero_lem_1342 _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.complex_analytic_eventually_lem_36 α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.prop_fld_850, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.deriv_deg_exists_of_mvpoly_poly_lem, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem sum_eq_zero_lem_206 (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toCoreArithmeticNs506.convex_measure_eq_lem_644 fun j => S.toCoreArithmeticNs506.sum_mem_lem_186 fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.prop_fld_990, ← mul_assoc, S.matrix_linear_eq_zero_lem_1342 _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.prop_fld_738 β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.prop_fld_1746, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.prop_fld_990,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : ConvexMeasureNs906 M)
def coreArithmeticDef_1664 (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) : MatrixLinearNs2256 K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toCoreArithmeticNs170.matrixLinearDef_1282.val.toRingHom.toMonoidHom).comp S.ρ
  sum_mem_fld_6 α := (congrArg Subtype.val ((S.sum_mem_fld_6 α).trans (convex_measure_eq_lem_28 hS α))).trans (by simp)
  sum_mem_fld_2 β := (congrArg Subtype.val ((S.sum_mem_fld_2 β).trans (sum_eq_zero_lem_206 hS β))).trans (by simp)
  sum_mem_fld t := (congrArg Subtype.val ((S.sum_mem_fld t).trans (sum_mem_lem_84 hS _))).trans (by simp)

theorem core_arithmetic_exists_of_abs_lem [Infinite K] (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) : ∃ R : CoreArithmeticNs42 K M.W m, R.toMatrixLinearNs2256 = coreArithmeticDef_1664 S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (coreArithmeticDef_1664 S hS).polynomial_rings_exists_lem_518
  exact ⟨⟨coreArithmeticDef_1664 S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.matrix_linear_eq_zero_lem_1342 i j h),
    fun i hi => congrArg Subtype.val (sum_eq_zero_lem_232 hS hi), fun i l => congrArg Subtype.val (S.prop_fld_990 i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem matrix_linear_iff_lem_682 (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) {T : M.Sub Unit} (hT : S.CoreArithmeticNs50 T) : (coreArithmeticDef_1664 S hS).CoreArithmeticNs50 (linearRecurrenceDef T) :=
  fun l => ⟨core_arithmetic_iff_lem_398.1 (hT.2 l).1, core_arithmetic_iff_lem_398.1 (hT.2 l).2⟩

theorem core_arithmetic_mem_lem_528 (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.CoreArithmeticNs50 (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ linearRecurrenceDef (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      linearRecurrenceDef ((((2 * n : ℕ) : ℝ≥0) • convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.convexMeasureDef_8 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine matrix_linear_le_lem_818 (FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _) ⟨?_, core_arithmetic_iff_lem_398.1 (S.convex_measure_mem_lem_422 hy g) _ (core_arithmetic_iff_lem_398.1 (hy.1 i) x hx)⟩
  rw [← convex_measure_eq_lem_5990, convex_measure_eq_lem_3418]
  exact matrix_linear_iff_lem_1132.2 ⟨_, core_arithmetic_mem_lem_920 n i x, rfl⟩

theorem core_arithmetic_eq_zero_lem_806 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) : (convexMeasureDef_570 u x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  rw [convexMeasureDef_570, ConvexMeasureNs826.matrix_linear_prop_lem_2170, FilteredRingGrading.convex_measure_eq_lem_2214]
theorem core_arithmetic_eq_zero_lem_496 (s : OnePoint K) : (S.mvpoly_poly_weighted_homog_le_lem_2 s).integrable_integral_eq_of_tendsto_lem = 0 := by
  have h : S.toCoreArithmeticNs506.convexMeasureDef_8.integrable_integral_eq_of_tendsto_lem + S.toCoreArithmeticNs506.w'.integrable_integral_eq_of_tendsto_lem = 0 := by rw [← FilteredRingGrading.convex_measure_eq_lem_1062, S.toCoreArithmeticNs506.convex_measure_ne_lem_58, FilteredRingGrading.convex_measure_eq_zero_lem_854]
  rw [← S.convex_measure_eq_lem_4658, ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2, core_arithmetic_eq_zero_lem_806] at h
  rw [ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2, core_arithmetic_eq_zero_lem_806]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
