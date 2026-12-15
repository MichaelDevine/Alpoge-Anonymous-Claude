module
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsMatrixLinearMemPart2
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsModuleCoeffDegSum
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
open ConvexMeasureNs2026 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {m : ℕ}

theorem core_arithmetic_iff_lem_398 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ linearRecurrenceDef T, f.1 x ∈ linearRecurrenceDef T := by
  simp only [Stab, CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_532, matrix_linear_iff_lem_1232]
  exact ⟨fun h x hx => h _ hx, fun h x hx => h (x ()) hx⟩
theorem matrix_linear_iff_lem_1132 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {T : M.Sub Unit} {y : M.W} :
    y ∈ linearRecurrenceDef (T.matrixLinearDef_58 f) ↔ ∃ x ∈ linearRecurrenceDef T, f.1 x = y := by
  rw [matrix_linear_iff_lem_1232]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), matrix_linear_iff_lem_1232.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨_, matrix_linear_iff_lem_1232.1 hx, funext fun _ => e⟩⟩

private theorem submodule_eq_zero_lem_48 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (x : M.W) : f.1 x ∈ linearRecurrenceDef (IsSubmoduleAbsExistsPred2 f) :=
  matrix_linear_iff_lem_1232.2 ⟨fun _ => x, Submodule.mem_top, rfl⟩

section Cells
variable {G : CoreArithmeticNs506 M}
theorem sum_eq_zero_lem_232 (hG : G.ConvexMeasureCalculusNs m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem sum_mem_lem_84 (hG : G.ConvexMeasureCalculusNs m) (f : ℤ → K) : G.polynomial_rings_eq_lem_74 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i :=
  G.convex_measure_eq_lem_644 fun j => by
    simp only [CoreArithmeticNs506.convex_measure_eq_lem_7614, Finset.sum_mul, smul_mul_assoc, CoreArithmeticNs506.sum_mem_lem_870, smul_ite, _root_.smul_zero,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [sum_eq_zero_lem_232 hG h, _root_.smul_zero]
theorem supp_sum_mem_lem_58 (hG : G.ConvexMeasureCalculusNs m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.toCoreArithmeticNs170.matrixLinearDef_1282 => f.1 x) ((sum_mem_lem_84 hG 1).symm.trans G.convex_measure_eq_lem_1564)
theorem matrix_linear_mem_lem_2280 (i : ℤ) (x : M.W) : (G.π i).1 x ∈ linearRecurrenceDef (G.suppSumProdDef i) := matrix_linear_le_lem_818 (G.convex_measure_le_lem_3404 le_rfl) (submodule_eq_zero_lem_48 _ x)
theorem core_arithmetic_eq_zero_lem_692 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ linearRecurrenceDef (G.suppSumProdDef j)) : (G.π i).1 x = 0 := by
  rw [CoreArithmeticNs506.convex_measure_eq_lem_3070, matrix_linear_iff_lem_1232] at hx
  obtain ⟨y, -, hy⟩ := hx
  have e : G.π i * G.card_abs_prod_le_lem (Set.Ici j) = 0 := by
    rw [CoreArithmeticNs506.card_abs_prod_le_lem, CoreArithmeticNs506.convex_measure_eq_lem_3544, Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
  rw [← congrFun hy ()]
  simpa using congrArg (fun z : M.toCoreArithmeticNs170.matrixLinearDef_1282 => z.1 (y ())) e
theorem core_arithmetic_eq_lem_6918 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step a = G.suppSumProdDef ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), CoreArithmeticNs506.convex_measure_eq_lem_3514]
  simp
private theorem matrix_linear_eq_zero_lem_136 : (((2 * 0 : ℕ) : ℝ≥0) • G.convexMeasureDef_8) = 0 := by simp
theorem core_arithmetic_mem_lem_920 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ linearRecurrenceDef ((((2 * n : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [matrix_linear_eq_zero_lem_136, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs with h
    · exact matrix_linear_iff_lem_1232.2 Submodule.mem_top
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [core_arithmetic_eq_lem_6918 hn, e, Int.ceil_intCast]
    exact matrix_linear_mem_lem_2280 i x
theorem core_arithmetic_le_lem_650 {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ linearRecurrenceDef ((((2 * n : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [matrix_linear_eq_zero_lem_136, FilteredRingGrading.convex_measure_ne_zero_lem_168] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (matrix_linear_iff_lem_1232.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [core_arithmetic_eq_lem_6918 hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h => hi (core_arithmetic_eq_zero_lem_692 h hx)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
    linarith
end Cells

section Pre
variable {S : CoreArithmeticNs3906 M} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m)
include hS
theorem convex_measure_eq_lem_28 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toCoreArithmeticNs506.convex_measure_eq_lem_644 fun j => S.toCoreArithmeticNs506.sum_mem_lem_186 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge j i with h | h
  · rw [S.complex_analytic_eventually_lem_36 α i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, S.deriv_deg_exists_of_mvpoly_poly_lem, mul_assoc, S.matrix_linear_eq_zero_lem_1342 _ _ (by omega), mul_zero, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.prop_fld_850, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, S.deriv_deg_exists_of_mvpoly_poly_lem, mul_assoc, S.matrix_linear_eq_zero_lem_1342 _ _ (by omega), mul_zero, _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, S.deriv_deg_exists_of_mvpoly_poly_lem, mul_assoc, S.idem]
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul, zero_mul]
    · rw [hS (i + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), mul_zero]
theorem sum_eq_zero_lem_206 (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toCoreArithmeticNs506.convex_measure_eq_lem_644 fun j => S.toCoreArithmeticNs506.sum_mem_lem_186 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge i j with h | h
  · rw [S.prop_fld_738 β i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.prop_fld_990, ← mul_assoc, S.matrix_linear_eq_zero_lem_1342 _ _ (by omega), zero_mul, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.prop_fld_1746, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.prop_fld_990, ← mul_assoc, S.matrix_linear_eq_zero_lem_1342 _ _ (by omega), zero_mul,
          _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.prop_fld_990, ← mul_assoc, S.idem, S.prop_fld_990]
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero]
    · rw [hS (j + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), zero_mul, zero_mul]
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
  obtain ⟨ϱ, hc, core_arithmetic_eq_lem_15176, hd, hl, zmodDef_48⟩ := (coreArithmeticDef_1664 S hS).polynomial_rings_exists_lem_518
  exact ⟨{ coreArithmeticDef_1664 S hS with
    idem := fun i => congrArg Subtype.val (S.idem i)
    matrix_linear_eq_zero_lem_1342 := fun i j h => congrArg Subtype.val (S.matrix_linear_eq_zero_lem_1342 i j h)
    out := fun i hi => congrArg Subtype.val (sum_eq_zero_lem_232 hS hi)
    prop_fld_990 := fun i l => congrArg Subtype.val (S.prop_fld_990 i l)
    ϱ := ϱ, prop_fld_1020 := hc, sum_mem_fld_4 := core_arithmetic_eq_lem_15176, prop_fld_1618 := hd
    prop_fld_1094 := fun s g hg => hl s g fun i j => core_arithmetic_iff_lem_306.1 (hg i j)
    prop_fld_980 := zmodDef_48 }, rfl⟩

theorem matrix_linear_iff_lem_682 (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) {T : M.Sub Unit} (hT : S.CoreArithmeticNs50 T) : (coreArithmeticDef_1664 S hS).CoreArithmeticNs50 (linearRecurrenceDef T) :=
  fun l => ⟨core_arithmetic_iff_lem_398.1 (hT.2 l).1, core_arithmetic_iff_lem_398.1 (hT.2 l).2⟩

theorem core_arithmetic_mem_lem_528 (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.CoreArithmeticNs50 (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ linearRecurrenceDef (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      linearRecurrenceDef ((((2 * n : ℕ) : ℝ≥0) • convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.convexMeasureDef_8 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have h₁ : (S.ρ g).1.1 ((S.π i).1 x) ∈ linearRecurrenceDef ((((2 * n : ℕ) : ℝ≥0) • convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.convexMeasureDef_8).step (n * (2 * i + 1))) := by
    rw [← convex_measure_eq_lem_5990, convex_measure_eq_lem_3418]
    exact matrix_linear_iff_lem_1132.2 ⟨_, core_arithmetic_mem_lem_920 n i x, rfl⟩
  have h₂ : (S.ρ g).1.1 ((S.π i).1 x) ∈ linearRecurrenceDef (y.step a) := core_arithmetic_iff_lem_398.1 (S.convex_measure_mem_lem_422 hy g) _ (core_arithmetic_iff_lem_398.1 (hy.1 i) x hx)
  exact matrix_linear_le_lem_818 (FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _) (matrix_linear_iff_lem_1232.2 ⟨matrix_linear_iff_lem_1232.1 h₁, matrix_linear_iff_lem_1232.1 h₂⟩)

theorem core_arithmetic_eq_zero_lem_806 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) : (convexMeasureDef_570 u x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  unfold convexMeasureDef_570 ConvexMeasureNs826.matrix_linear_prop_lem_2170
  exact FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ x
theorem core_arithmetic_eq_zero_lem_496 (s : OnePoint K) : (S.mvpoly_poly_weighted_homog_le_lem_2 s).integrable_integral_eq_of_tendsto_lem = 0 := by
  have h := S.toCoreArithmeticNs506.convex_measure_ne_lem_58.integrable_integral_eq_of_tendsto_lem
  rw [← S.convex_measure_eq_lem_4658, ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2, core_arithmetic_eq_zero_lem_806] at h
  rw [ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2, core_arithmetic_eq_zero_lem_806]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
