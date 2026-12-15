module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardLe308

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs3666

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]
namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs)

theorem convex_measure_prop_lem_942 (S : Fin C.n → M.Sub ι) :
    matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.card_le_lem_4 S) = ∑ j, (matrixLinearDef_900 (S j ⊓ C.up ι j) - matrixLinearDef_900 (S j ⊓ C.low ι j)) := by
  simp only [matrix_linear_prop_lem_1754, convex_measure_eq_of_measurable_lem_96]

theorem convex_measure_prop_lem_682 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.card_le_lem_4 S) - matrixLinearDef_900 (M := C.matrixLinearDef_1292) (C.card_le_lem_4 S') ≤ ∑ j, (matrixLinearDef_900 (S j) - matrixLinearDef_900 (S' j)) := by
  rw [convex_measure_prop_lem_942, convex_measure_prop_lem_942, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (C.up ι j) (h j)
  have h₂ := core_arithmetic_le_lem_1328 (inf_le_inf_right (C.low ι j) (h j))
  simp only [convex_measure_eq_lem_1920, inf_comm (C.up ι j)] at h₁
  linarith

theorem convex_measure_prop_lem_456 (c : Fin C.n → ℝ) (y : M.F) :
    ConvexMeasureRingNs (L := C.matrixLinearDef_1292.Sub Unit) fun a => C.card_le_lem_4 fun j => y.step (a + c j) := by
  refine FilteredRingGrading.convex_measure_prop_of_sum_lem_54 (fun j => y.convex_measure_eq_lem_126 (-c j))
    (fun a b h => C.matrix_linear_le_lem_1014 fun j => C.convex_measure_le_of_measurable_lem_48 j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [convex_measure_eq_lem_1920] using C.convex_measure_prop_lem_682 fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [convex_measure_eq_lem_1920, C.abs_lt_lem_46, convex_measure_eq_zero_lem_754] using
      C.convex_measure_prop_lem_682 (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [convex_measure_eq_lem_1920, C.matrix_linear_le_lem_1688, PlacedTensorLiouville.mass_2] using
      C.convex_measure_prop_lem_682 (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def mvpolyPolyDef_12 (c : Fin C.n → ℝ) (y : M.F) : C.matrixLinearDef_1292.F := FilteredRingGrading.convexMeasureDef_16 _ (C.convex_measure_prop_lem_456 c y)
theorem convex_measure_eq_lem_6572 (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.mvpolyPolyDef_12 c y).step a = C.card_le_lem_4 fun j => y.step (a + c j) := rfl
theorem convex_measure_eq_lem_2100 (y : M.F) (a : ℝ) : (C.convex_measure_eq_lem_2172 y).step a = C.convexMeasureDef_832 Unit (y.step a) := rfl
theorem convex_measure_le_lem_3750 (y : M.F) : C.mvpolyPolyDef_12 0 y = C.convex_measure_eq_lem_2172 y := by
  ext1
  funext a
  simp [convex_measure_eq_lem_6572, convex_measure_eq_lem_2100, matrix_linear_eq_lem_12830]
theorem convex_measure_eq_lem_6198 (t : ℝ≥0) (y : M.F) : C.convex_measure_eq_lem_2172 (t • y) = t • C.convex_measure_eq_lem_2172 y := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ t y
theorem convex_measure_eq_lem_7460 (y : M.F) : (C.convex_measure_eq_lem_2172 y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ y
theorem convex_measure_eq_lem_1624 (y : M.F) : (C.convex_measure_eq_lem_2172 y).schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ y
theorem convex_measure_le_lem_624 (y : M.F) : norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_2172 y) = norm_integral_eq_of_measurable_lem y := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ y y).2
theorem convex_measure_le_lem_3592 (y y' : M.F) : dist (C.convex_measure_eq_lem_2172 y) (C.convex_measure_eq_lem_2172 y') ≤ dist y y' := by
  simpa [convex_measure_eq_lem_2172] using (FilteredRingGrading.convex_measure_eq_lem_5148 _ _ _).dist_le_mul y y'

def artinGaloisDef_40 (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (matrixLinearDef_900 (C.up Unit j) - matrixLinearDef_900 (C.low Unit j))

private theorem sum_eq_lem_336 (c : Fin C.n → ℝ) (y : M.F) : (C.mvpolyPolyDef_12 c y).integrable_integral_eq_of_tendsto_lem =
    ∑ j, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.up Unit j)) y - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.low Unit j)) y) - C.artinGaloisDef_40 c := by
  have hm : PlacedTensorLiouville.mass_2 (C.matrixLinearDef_1292.Sub Unit) = ∑ j, (matrixLinearDef_900 (C.up Unit j) - matrixLinearDef_900 (C.low Unit j)) := by
    rw [PlacedTensorLiouville.mass_2, ← C.matrix_linear_le_lem_1688 (S := fun _ => ⊤) fun _ => le_top, convex_measure_eq_lem_1920, convex_measure_prop_lem_942]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => FilteredRingGrading.integrable_le_lem_4 S (y.convex_measure_eq_lem_126 (-c j))
  have e : ∀ a, val ((C.mvpolyPolyDef_12 c y).step a) - (if a ≤ 0 then PlacedTensorLiouville.mass_2 (C.matrixLinearDef_1292.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.convex_measure_eq_lem_126 (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.convex_measure_eq_lem_126 (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [convex_measure_eq_lem_6572, convex_measure_eq_lem_1920, convex_measure_prop_lem_942, hm]
    simp only [convex_measure_eq_lem_1920, FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [FilteredRingGrading.abs_integral_le_lem]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), artinGaloisDef_40, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← FilteredRingGrading.integral_le_lem_134, ← FilteredRingGrading.integral_le_lem_134, FilteredRingGrading.convex_measure_eq_lem_5708,
    FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_3758, FilteredRingGrading.convex_measure_eq_lem_3758, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
  ring

theorem convex_measure_eq_lem_1950 (c : Fin C.n → ℝ) (y : M.F) : (C.mvpolyPolyDef_12 c y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem - C.artinGaloisDef_40 c := by
  have h := C.sum_eq_lem_336 0 y
  rw [convex_measure_le_lem_3750, convex_measure_eq_lem_7460] at h
  rw [sum_eq_lem_336, h]
  simp [artinGaloisDef_40]

theorem convex_measure_eq_lem_528 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.abelianHeightsDef_4 j (y.step a) ⊓ C.abelianHeightsDef_4 j (z.step b) ≤ C.abelianHeightsDef_4 j (y.step a ⊓ z.step b)) :
    C.mvpolyPolyDef_12 c y ⊞₂ C.mvpolyPolyDef_12 c' z = C.mvpolyPolyDef_12 (c + c') (y ⊞₂ z) := by
  refine FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) (le_of_eq ?_)
  · rw [convex_measure_eq_lem_6572, convex_measure_eq_lem_6572, convex_measure_eq_lem_6572, matrix_linear_eq_lem_132, ← C.matrix_linear_le_lem_1310 fun j => (y ⊞₂ z).step _]
    refine C.matrix_linear_le_lem_1014 fun j => C.convex_measure_le_of_measurable_lem_48 j ((h j _ _).trans (C.convex_measure_le_of_measurable_lem_48 j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact FilteredRingGrading.convex_measure_le_lem_2472 y z _ _
  · simp only [convex_measure_eq_lem_1950, FilteredRingGrading.convex_measure_eq_lem_1062, artinGaloisDef_40, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem convex_measure_le_lem_3388 (c c' : Fin C.n → ℝ) (y : M.F) : C.mvpolyPolyDef_12 c 0 ⊞₂ C.mvpolyPolyDef_12 c' y = C.mvpolyPolyDef_12 (c + c') y := by
  rw [C.convex_measure_eq_lem_528 c c', convex_measure_eq_lem_2438]
  intro j a b
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem convex_measure_le_lem_3838 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.mvpolyPolyDef_12 c y) (C.mvpolyPolyDef_12 c y') ≤ dist y y' := by
  have e : ∀ y, C.mvpolyPolyDef_12 c y = C.mvpolyPolyDef_12 c 0 ⊞₂ C.convex_measure_eq_lem_2172 y := fun y => by rw [← convex_measure_le_lem_3750, convex_measure_le_lem_3388, add_zero]
  rw [e y, e y']
  exact (convex_measure_eq_lem_7224 _ _ _ _).trans (by simpa using C.convex_measure_le_lem_3592 y y')

theorem convex_measure_eq_zero_lem_824 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.mvpolyPolyDef_12 c z = 0 := by
  ext1
  funext a
  rw [convex_measure_eq_lem_6572, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs with ha
  · exact C.matrix_linear_le_lem_1688 fun j => (matrix_mem_lem_262 _).trans_le (h j _ (by linarith))
  · exact C.abs_lt_lem_46 fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (matrix_mem_lem_262 _).symm

end ConvexMeasureClassesNs

theorem convex_measure_exists_lem_216 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.ConvexMeasureClassesNs) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ norm_integral_eq_of_measurable_lem (C.mvpolyPolyDef_12 c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(PlacedTensorLiouville.mass_2 (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(PlacedTensorLiouville.mass_2 (M.Sub Unit)) + 1) with prop_fld_1140
  have hδ : 0 < δ := by positivity
  set Z := (V.convex_measure_le_lem_8 n).convex_measure_prop_lem δ 0 hδ with IsConvexMeasureExistsPred82
  have sum_ne_zero_of_abs_lem : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.convex_measure_le_lem_8 n) Z
    have h₂ := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ (V.convex_measure_le_lem_8 n)
    have h₃ : δ * √(PlacedTensorLiouville.mass_2 (M.Sub Unit)) ≤ η / 2 := by
      rw [prop_fld_1140, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.convex_measure_le_lem_8 n).step (δ * ⌈a / δ⌉) := fun a => by simp [IsConvexMeasureExistsPred82]
  have measurableDef_6 : ∀ k : ℤ, Z.step (δ * k) = (V.convex_measure_le_lem_8 n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.ConvexMeasureClassesNs :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [measurableDef_6]
        exact (FilteredRingGrading.convex_measure_prop_lem_1338 V n).low _ (by simp; linarith)
      last := by
        rw [measurableDef_6]
        exact (FilteredRingGrading.convex_measure_prop_lem_1338 V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [measurableDef_6, FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [norm_integral_eq_of_measurable_lem, ← C.convex_measure_eq_zero_lem_824 (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.convex_measure_le_lem_3838 _ _ _).trans sum_ne_zero_of_abs_lem
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [measurableDef_6, step]
      refine (V.convex_measure_le_lem_8 n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end ConvexMeasureNs826
end PlacedTensorLiouville
