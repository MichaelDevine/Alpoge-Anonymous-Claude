module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1500ConvexMeasureNs1880Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
theorem ConvexMeasureRingNs.convex_measure_prop_lem_4 {L : Type*} [CoreArithmeticExtendNs4 L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    ConvexMeasureRingNs f := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := And.intro low high
  have hlo : ∀ a ≤ -(|a₀| + |b₀|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (ha₀ ▸ anti (by linarith [neg_abs_le a₀, abs_nonneg b₀]))
  have hhi : ∀ a > |a₀| + |b₀|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hb₀ ▸ anti (by linarith [le_abs_self b₀, abs_nonneg a₀]))
  have computable_eq_lem_550 := FilteredRingGrading.integrable_eq_lem_4 anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), computable_eq_lem_550.1, computable_eq_lem_550.2⟩
  obtain ⟨ε, hε, hs⟩ := left a
  exact iInf₂_le_of_le (a - ε / 2) (by simpa)
    (hs _ ⟨by linarith, by linarith⟩).le

namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section
variable {J : Type} [Fintype J]
theorem matrix_linear_iff_lem_502 (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (sum_eq_of_has_deriv_lem A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold sum_eq_of_has_deriv_lem
  rw [ConvexMeasureNs826.core_arithmetic_iff_lem_558]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (arithmeticAction M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (matrix_sum_iff_lem_12 _ x u).trans (by classical simp)
theorem sum_eq_lem_2432 (A : J → M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (sum_eq_of_has_deriv_lem A) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (A j) := by
  have e : sum_eq_of_has_deriv_lem A = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (Equiv.punitProd J)) := CoreArithmeticNs170.Sub.ext fun x => by
    rw [matrix_linear_iff_lem_502, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
    rfl
  rw [e, ConvexMeasureNs826.core_arithmetic_eq_lem_11262, ConvexMeasureNs826.card_sum_eq_lem_26]
theorem convex_measure_le_lem_648 (A B : J → M.Sub Unit) : sum_eq_of_has_deriv_lem A ⊓ sum_eq_of_has_deriv_lem B = sum_eq_of_has_deriv_lem fun j => A j ⊓ B j :=
  CoreArithmeticNs170.Sub.ext fun x => by simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_lem_502, forall_and]
theorem convex_measure_le_lem_480 {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : sum_eq_of_has_deriv_lem A ≤ sum_eq_of_has_deriv_lem B :=
  CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => (matrix_linear_iff_lem_502 B x).2 fun j => h j ((matrix_linear_iff_lem_502 A x).1 hx j)
theorem convex_measure_eq_lem_6178 : sum_eq_of_has_deriv_lem (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  CoreArithmeticNs170.Sub.ext fun x => by simp [matrix_linear_iff_lem_502]
theorem matrix_linear_eq_lem_10586 : sum_eq_of_has_deriv_lem (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  CoreArithmeticNs170.Sub.ext fun x => by simp [matrix_linear_iff_lem_502, funext_iff]
theorem convex_measure_eq_lem_2670 (x : J → M.F) : ConvexMeasureRingNs fun a => sum_eq_of_has_deriv_lem fun j => (x j).step a :=
  FilteredRingGrading.convex_measure_eq_of_mono_sum_lem (f := sum_eq_of_has_deriv_lem) (fun _ _ h => convex_measure_le_lem_480 h) convex_measure_eq_lem_6178 matrix_linear_eq_lem_10586
    (fun U V _ => by simp [ConvexMeasureNs826.convex_measure_eq_lem_1920, sum_eq_lem_2432]) x
def convexMeasureDef_684 (x : J → M.F) : FilteredRingGrading (M.Sub J) := (convex_measure_eq_lem_2670 x).convexMeasureDef_370
private theorem sum_eq_lem_2534 (x : J → M.F) (a : ℝ) :
    (convexMeasureDef_684 x).step a = sum_eq_of_has_deriv_lem fun j => (x j).step a := rfl
private theorem sum_eq_lem_1604 (x y : J → M.F) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (convexMeasureDef_684 x) (convexMeasureDef_684 y) = ∑ j, FilteredRingGrading.complex_analytic_eq_lem_698 (x j) (y j) := by
  refine FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, sum_eq_lem_2534, sum_eq_lem_2534, convex_measure_le_lem_648]
  exact (Finset.sum_congr rfl fun j _ => FilteredRingGrading.tendsto_eq_lem_66 _ _ a b).trans (sum_eq_lem_2432 _).symm
theorem sum_eq_lem_264 (x y : J → M.F) : tensorLiouvilleDef_126 (convexMeasureDef_684 x) (convexMeasureDef_684 y) = ∑ j, tensorLiouvilleDef_126 (x j) (y j) := by
  simp only [FilteredRingGrading.integral_eq_lem_164]
  rw [sum_eq_lem_1604, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (FilteredRingGrading.convex_measure_eq_lem_2558 _ _).integrable_mul (FilteredRingGrading.convex_measure_eq_lem_464 _ _)]
private theorem sum_eq_lem_1996 (x y : J → M.F) :
    dist (convexMeasureDef_684 x) (convexMeasureDef_684 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, sum_eq_lem_264]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem convex_measure_eq_lem_344 (c : ℝ≥0) (x : J → M.F) : c • convexMeasureDef_684 x = convexMeasureDef_684 fun j => c • x j := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, sum_eq_lem_2534, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs <;> simp [convex_measure_eq_lem_6178, matrix_linear_eq_lem_10586]
  · simp only [FilteredRingGrading.convex_measure_eq_lem_7182 hc, sum_eq_lem_2534]
theorem convex_measure_eq_lem_5040 (x y : J → M.F) : convexMeasureDef_684 x ⊞₂ convexMeasureDef_684 y = convexMeasureDef_684 fun j => x j ⊞₂ y j := by
  have matrixDef_808 : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (convexMeasureDef_684 u) (convexMeasureDef_684 v) = c * dist (convexMeasureDef_684 x) (convexMeasureDef_684 y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, sum_eq_lem_1996, sum_eq_lem_1996,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have det_eq_lem_278 : (1 / 2 : ℝ≥0) • (convexMeasureDef_684 fun j => x j ⊞₂ y j) = convexMeasureDef_684 fun j => mid (x j) (y j) := by
    simp only [convex_measure_eq_lem_344, convex_measure_le_lem_1232]
  have e : (1 / 2 : ℝ≥0) • (convexMeasureDef_684 fun j => x j ⊞₂ y j) = mid (convexMeasureDef_684 x) (convexMeasureDef_684 y) := by
    refine convex_measure_eq_lem_4812 (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [det_eq_lem_278]
    · exact (matrixDef_808 _ _ (by norm_num) fun j => convex_measure_mem_lem_296 _ _ (by norm_num)).le
    · exact (matrixDef_808 _ _ (by norm_num) fun j => convex_measure_eq_lem_434 _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (convexMeasureDef_684 x) (convexMeasureDef_684 y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem ConvexMeasureNs836.computable_eq_lem_14 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) : z.ConvexMeasureNs78 R :=
  ConvexMeasureNs1500.ConvexMeasureNs1880.computable_exists_lem_38 h.1 h.2.1 h.2.2
private theorem convex_measure_prop_lem_872 {z : M.F} {R : ℕ} (h : ConvexMeasureNs1500.ConvexMeasureNs1880 z) {r : ℝ}
    (hr : z.ConvexMeasureNs78 r) (le : r ≤ R) : ConvexMeasureNs836 z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem convex_measure_eq_lem_3178 (R : ℕ) (z : M.F) (a : ℝ) :
    (convex_measure_eq_lem_3002 R z).step a = (z.convex_measure_le_lem_8 R).step (⌈a⌉ : ℤ) := by
  simp [convex_measure_eq_lem_3002]
theorem convex_measure_eq_lem_1544 (R : ℕ) (z : M.F) : ConvexMeasureNs836 (convex_measure_eq_lem_3002 R z) R := by
  refine ⟨fun a => by simp [convex_measure_eq_lem_3178], ?_, ?_⟩
  · simp [convex_measure_eq_lem_3178, FilteredRingGrading.convex_measure_le_lem_2954, Int.ceil_neg]
  · rw [convex_measure_eq_lem_3178]
    exact (FilteredRingGrading.convex_measure_prop_lem_1338 z R).high _ (by simp)
theorem ConvexMeasureNs836.convex_measure_eq_lem_3002 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) : convex_measure_eq_lem_3002 R z = z := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_eq_lem_3178, FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (by simpa using h.computable_eq_lem_14)]
  exact (h.1 a).symm
theorem ConvexMeasureNs836.mono {z : M.F} {R R' : ℕ} (h : ConvexMeasureNs836 z R) (hR : R ≤ R') : ConvexMeasureNs836 z R' :=
  convex_measure_prop_lem_872 h.1 h.computable_eq_lem_14 (by exact_mod_cast hR)
theorem ConvexMeasureNs836.mvpoly_poly_eq_lem_20 : ConvexMeasureNs836 (0 : M.F) 0 :=
  ⟨ConvexMeasureNs1500.ConvexMeasureNs1880.mvpoly_poly_eq_lem_20, by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168], by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]⟩
theorem ConvexMeasureNs836.box {z z' : M.F} {R R' : ℕ} (h : ConvexMeasureNs836 z R) (h' : ConvexMeasureNs836 z' R') : ConvexMeasureNs836 (z ⊞₂ z') (R + R') :=
  convex_measure_prop_lem_872 (ConvexMeasureNs1500.ConvexMeasureNs1880.box h.1 h'.1) (ConvexMeasureNs1500.convex_measure_eq_lem_7386 h.computable_eq_lem_14 h'.computable_eq_lem_14)
    (by simp)
theorem ConvexMeasureNs836.convex_measure_prop_lem_1492 {z z' : M.F} {R R' : ℕ} (h : ConvexMeasureNs836 z R) (h' : ConvexMeasureNs836 z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [ConvexMeasureNs1500.ConvexMeasureNs1880.convex_measure_prop_lem_1492 h.1 h'.1, Int.ceil_intCast]
theorem ConvexMeasureNs836.smul {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) (n : ℕ) : ConvexMeasureNs836 ((n : ℝ≥0) • z) (n * R) :=
  convex_measure_prop_lem_872 (ConvexMeasureNs1500.ConvexMeasureNs1880.smul h.1 n) (h.computable_eq_lem_14.smul n) (by simp)
theorem ConvexMeasureNs836.convex_measure_eq_lem_126 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) (q : ℤ) : ConvexMeasureNs836 (z.convex_measure_eq_lem_126 q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  refine convex_measure_prop_lem_872 (ConvexMeasureNs1500.ConvexMeasureNs1880.convex_measure_eq_lem_126 h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => h.computable_eq_lem_14.low _ (by linarith), fun a ha => h.computable_eq_lem_14.high _ (by linarith)⟩
    (by simp)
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
