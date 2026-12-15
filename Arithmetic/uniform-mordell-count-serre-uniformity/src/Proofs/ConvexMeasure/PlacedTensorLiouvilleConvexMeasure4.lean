module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5
import Proofs.ConvexMeasure.ConvexMeasureNs1500ConvexMeasureNs1880

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
theorem ConvexMeasureRingNs.convex_measure_prop_lem_4 {L : Type*} [CoreArithmeticExtendNs4 L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    ConvexMeasureRingNs f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := FilteredRingGrading.integrable_eq_lem_4 anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section
variable {J : Type} [Fintype J]
theorem matrix_linear_iff_lem_502 (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (sum_eq_of_has_deriv_lem A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  ConvexMeasureNs826.core_arithmetic_iff_lem_558.trans (forall_congr' fun j => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450 (f := fun _ : Unit => j))
theorem sum_eq_lem_2432 (A : J → M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (sum_eq_of_has_deriv_lem A) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (A j) := by
  have e : sum_eq_of_has_deriv_lem A = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (Equiv.uniqueProd J Unit)) := CoreArithmeticNs170.Sub.ext fun x => by
    rw [matrix_linear_iff_lem_502, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
    rfl
  rw [e, ConvexMeasureNs826.core_arithmetic_eq_lem_11262, ConvexMeasureNs826.card_sum_eq_lem_26]
theorem convex_measure_le_lem_648 (A B : J → M.Sub Unit) : sum_eq_of_has_deriv_lem A ⊓ sum_eq_of_has_deriv_lem B = sum_eq_of_has_deriv_lem fun j => A j ⊓ B j := CoreArithmeticNs170.Sub.ext fun x =>
  ((and_congr (matrix_linear_iff_lem_502 A x) (matrix_linear_iff_lem_502 B x)).trans forall_and.symm).trans (matrix_linear_iff_lem_502 (fun j => A j ⊓ B j) x).symm
theorem convex_measure_le_lem_480 {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : sum_eq_of_has_deriv_lem A ≤ sum_eq_of_has_deriv_lem B :=
  fun x hx => (matrix_linear_iff_lem_502 B x).2 fun j => h j ((matrix_linear_iff_lem_502 A x).1 hx j)
theorem convex_measure_eq_lem_6178 : sum_eq_of_has_deriv_lem (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (matrix_linear_iff_lem_502 _ x).2 fun _ => trivial
theorem matrix_linear_eq_lem_10586 : sum_eq_of_has_deriv_lem (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((matrix_linear_iff_lem_502 _ x).1 hx j) ()
theorem convex_measure_eq_lem_2670 (x : J → M.F) : ConvexMeasureRingNs fun a => sum_eq_of_has_deriv_lem fun j => (x j).step a :=
  FilteredRingGrading.convex_measure_eq_of_mono_sum_lem (f := sum_eq_of_has_deriv_lem) (fun _ _ => convex_measure_le_lem_480) convex_measure_eq_lem_6178 matrix_linear_eq_lem_10586
    (fun U V _ => by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, sum_eq_lem_2432, Finset.sum_sub_distrib, le_refl]) x
def convexMeasureDef_684 (x : J → M.F) : FilteredRingGrading (M.Sub J) := (convex_measure_eq_lem_2670 x).convexMeasureDef_370
private theorem sum_eq_lem_2534 (x : J → M.F) (a : ℝ) : (convexMeasureDef_684 x).step a = sum_eq_of_has_deriv_lem fun j => (x j).step a := rfl
private theorem sum_eq_lem_1604 (x y : J → M.F) : FilteredRingGrading.complex_analytic_eq_lem_698 (convexMeasureDef_684 x) (convexMeasureDef_684 y) = ∑ j, FilteredRingGrading.complex_analytic_eq_lem_698 (x j) (y j) :=
  FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [sum_eq_lem_2534, sum_eq_lem_2534, convex_measure_le_lem_648, ConvexMeasureNs826.convex_measure_eq_lem_1920, sum_eq_lem_2432, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => FilteredRingGrading.tendsto_eq_lem_66 (x j) (y j) a b
private theorem sum_eq_lem_1554 (x : J → M.F) : (convexMeasureDef_684 x).integrable_integral_eq_of_tendsto_lem = ∑ j, (x j).integrable_integral_eq_of_tendsto_lem := by
  simp only [fun j => FilteredRingGrading.integral_eq_lem_418 (x j) (x j), FilteredRingGrading.integral_eq_lem_418 (convexMeasureDef_684 x) (convexMeasureDef_684 x), sum_eq_lem_1604]
  exact integral_finsetSum_measure fun j _ => FilteredRingGrading.integrable_eq_lem_210 _ _
theorem sum_eq_lem_264 (x y : J → M.F) : tensorLiouvilleDef_126 (convexMeasureDef_684 x) (convexMeasureDef_684 y) = ∑ j, tensorLiouvilleDef_126 (x j) (y j) := by
  simp only [FilteredRingGrading.integral_eq_lem_164, sum_eq_lem_1604]
  exact integral_finsetSum_measure fun j _ => FilteredRingGrading.integrable_eq_lem_28 _ _
theorem convex_measure_eq_lem_5040 (x y : J → M.F) : convexMeasureDef_684 x ⊞₂ convexMeasureDef_684 y = convexMeasureDef_684 fun j => x j ⊞₂ y j := by
  refine FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) ?_
  · rw [sum_eq_lem_2534, sum_eq_lem_2534, convex_measure_le_lem_648]
    exact convex_measure_le_lem_480 fun j => FilteredRingGrading.convex_measure_le_lem_2472 _ _ a b
  · simp only [sum_eq_lem_1554, FilteredRingGrading.convex_measure_eq_lem_1062, Finset.sum_add_distrib, le_refl]
theorem convex_measure_eq_lem_344 (c : ℝ≥0) (x : J → M.F) : c • convexMeasureDef_684 x = convexMeasureDef_684 fun j => c • x j := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [sum_eq_lem_2534, FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_zero_lem_1130, FilteredRingGrading.convex_measure_le_lem_3048]
  split_ifs
  exacts [convex_measure_eq_lem_6178.symm, matrix_linear_eq_lem_10586.symm, rfl]
end

private theorem ConvexMeasureNs836.computable_eq_lem_14 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) : z.ConvexMeasureNs78 R := ConvexMeasureNs1500.ConvexMeasureNs1880.computable_exists_lem_38 h.1 h.2.1 h.2.2
private theorem convex_measure_prop_lem_872 {z : M.F} {R : ℕ} (h : ConvexMeasureNs1500.ConvexMeasureNs1880 z) {r : ℝ} (hr : z.ConvexMeasureNs78 r) (le : r ≤ R) :
    ConvexMeasureNs836 z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem convex_measure_eq_lem_3178 (R : ℕ) (z : M.F) (a : ℝ) : (convex_measure_eq_lem_3002 R z).step a = (z.convex_measure_le_lem_8 R).step (⌈a⌉ : ℤ) := by
  simp only [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, sub_zero, div_one, one_mul, zero_add]
theorem convex_measure_eq_lem_1544 (R : ℕ) (z : M.F) : ConvexMeasureNs836 (convex_measure_eq_lem_3002 R z) R := by
  have range := FilteredRingGrading.convex_measure_prop_lem_1338 z R
  refine ⟨fun a => by rw [convex_measure_eq_lem_3178, convex_measure_eq_lem_3178, Int.ceil_intCast], ?_, ?_⟩ <;> rw [convex_measure_eq_lem_3178]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem ConvexMeasureNs836.convex_measure_eq_lem_3002 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) : convex_measure_eq_lem_3002 R z = z :=
  FilteredRingGrading.ext (funext fun a => by rw [convex_measure_eq_lem_3178, FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (R := R) h.computable_eq_lem_14, ← h.1 a])
theorem ConvexMeasureNs836.mono {z : M.F} {R R' : ℕ} (h : ConvexMeasureNs836 z R) (hR : R ≤ R') : ConvexMeasureNs836 z R' :=
  convex_measure_prop_lem_872 h.1 h.computable_eq_lem_14 (Nat.cast_le.2 hR)
theorem ConvexMeasureNs836.mvpoly_poly_eq_lem_20 : ConvexMeasureNs836 (0 : M.F) 0 :=
  ⟨ConvexMeasureNs1500.ConvexMeasureNs1880.mvpoly_poly_eq_lem_20, FilteredRingGrading.convex_measure_lt_lem_302 (by simp), FilteredRingGrading.convex_measure_le_lem_886 (by simp)⟩
theorem ConvexMeasureNs836.box {z z' : M.F} {R R' : ℕ} (h : ConvexMeasureNs836 z R) (h' : ConvexMeasureNs836 z' R') : ConvexMeasureNs836 (z ⊞₂ z') (R + R') :=
  convex_measure_prop_lem_872 (ConvexMeasureNs1500.ConvexMeasureNs1880.box h.1 h'.1) (ConvexMeasureNs1500.convex_measure_eq_lem_7386 h.computable_eq_lem_14 h'.computable_eq_lem_14) (Nat.cast_add R R').ge
theorem ConvexMeasureNs836.convex_measure_prop_lem_1492 {z z' : M.F} {R R' : ℕ} (h : ConvexMeasureNs836 z R) (h' : ConvexMeasureNs836 z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [ConvexMeasureNs1500.ConvexMeasureNs1880.convex_measure_prop_lem_1492 h.1 h'.1, Int.ceil_intCast]
theorem ConvexMeasureNs836.smul {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) (n : ℕ) : ConvexMeasureNs836 ((n : ℝ≥0) • z) (n * R) :=
  convex_measure_prop_lem_872 (ConvexMeasureNs1500.ConvexMeasureNs1880.smul h.1 n) (h.computable_eq_lem_14.smul n) (by simp)
theorem ConvexMeasureNs836.convex_measure_eq_lem_126 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) (q : ℤ) : ConvexMeasureNs836 (z.convex_measure_eq_lem_126 q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨ConvexMeasureNs1500.ConvexMeasureNs1880.convex_measure_eq_lem_126 h.1 q, h.computable_eq_lem_14.low _ ?_, h.computable_eq_lem_14.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem ConvexMeasureNs836.integral_eq_lem_234 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) :
    z.integrable_integral_eq_of_tendsto_lem + R * M.mass_2 = ∑ i ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)) :=
  ConvexMeasureNs1500.ConvexMeasureNs1880.integral_eq_lem_234 h.1 h.computable_eq_lem_14
theorem ConvexMeasureNs836.finrank_abs_zmod_eq_lem {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) :
    norm_integral_eq_of_measurable_lem z ^ 2 = R ^ 2 * M.mass_2 + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)) :=
  ConvexMeasureNs1500.ConvexMeasureNs1880.finrank_abs_zmod_eq_lem h.1 h.computable_eq_lem_14
theorem ConvexMeasureNs836.sum_mem_lem_1380 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) (S : M.Sub Unit) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z + R * ConvexMeasureNs826.matrixLinearDef_900 S = ∑ i ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ z.step (R - i)) :=
  ConvexMeasureNs1500.ConvexMeasureNs1880.sum_mem_lem_1380 h.1 h.computable_eq_lem_14 S

end ConvexMeasureNs2026
end PlacedTensorLiouville
