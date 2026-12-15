module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart7
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart92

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
  have m := convex_measure_eq_lem_6674 (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [tendsto_mono_exists_lem_2.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    tendsto_mono_exists_lem_2.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem convex_measure_prop_lem_456 (c : Fin C.n → ℝ) (y : M.F) :
    ConvexMeasureRingNs (L := C.matrixLinearDef_1292.Sub Unit) fun a => C.card_le_lem_4 fun j => y.step (a + c j) := by
  refine FilteredRingGrading.convex_measure_prop_of_sum_lem_54 (fun j => y.convex_measure_eq_lem_126 (-c j)) (fun a b hab => C.matrix_linear_le_lem_1014 fun j =>
    C.convex_measure_le_of_measurable_lem_48 j (y.anti (by linarith))) (fun a b hab => ?_) (fun a => ?_) (fun a => ?_) <;>
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add, convex_measure_eq_lem_1920]
  · exact C.convex_measure_prop_lem_682 fun j => y.anti (by linarith)
  · simpa [C.abs_lt_lem_46 (S := fun _ => (⊥ : M.Sub Unit)) fun _ => bot_le, convex_measure_eq_zero_lem_754] using
      C.convex_measure_prop_lem_682 (S' := fun _ => ⊥) (S := fun j => y.step (a + c j)) fun _ => bot_le
  · simpa [C.matrix_linear_le_lem_1688 (S := fun _ => (⊤ : M.Sub Unit)) fun _ => le_top, PlacedTensorLiouville.mass_2,
      convex_measure_eq_lem_1920] using
      C.convex_measure_prop_lem_682 (S := fun _ => ⊤) (S' := fun j => y.step (a + c j)) fun _ => le_top

def mvpolyPolyDef_12 (c : Fin C.n → ℝ) (y : M.F) : C.matrixLinearDef_1292.F := FilteredRingGrading.convexMeasureDef_16 _ (C.convex_measure_prop_lem_456 c y)
theorem convex_measure_eq_lem_6572 (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.mvpolyPolyDef_12 c y).step a = C.card_le_lem_4 fun j => y.step (a + c j) := rfl
theorem convex_measure_eq_lem_2100 (y : M.F) (a : ℝ) : (C.convex_measure_eq_lem_2172 y).step a = C.convexMeasureDef_832 Unit (y.step a) := rfl
theorem convex_measure_le_lem_3750 (y : M.F) : C.mvpolyPolyDef_12 0 y = C.convex_measure_eq_lem_2172 y := FilteredRingGrading.ext (funext fun a => by
  simp only [convex_measure_eq_lem_6572, convex_measure_eq_lem_2100, matrix_linear_eq_lem_12830, Pi.zero_apply, add_zero])
theorem convex_measure_eq_lem_6198 (t : ℝ≥0) (y : M.F) : C.convex_measure_eq_lem_2172 (t • y) = t • C.convex_measure_eq_lem_2172 y :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ t y
theorem convex_measure_eq_lem_7460 (y : M.F) : (C.convex_measure_eq_lem_2172 y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ y
theorem convex_measure_eq_lem_1624 (y : M.F) : (C.convex_measure_eq_lem_2172 y).schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ y
theorem convex_measure_le_lem_624 (y : M.F) : norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_2172 y) = norm_integral_eq_of_measurable_lem y := (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1
  (by rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, convex_measure_eq_lem_1624])
theorem convex_measure_le_lem_3592 (y y' : M.F) : dist (C.convex_measure_eq_lem_2172 y) (C.convex_measure_eq_lem_2172 y') ≤ dist y y' :=
  ((FilteredRingGrading.convex_measure_eq_lem_5148 _ _ _).dist_le_mul y y').trans (by simp)

def artinGaloisDef_40 (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (matrixLinearDef_900 (C.up Unit j) - matrixLinearDef_900 (C.low Unit j))

private theorem sum_eq_lem_336 (c : Fin C.n → ℝ) (y : M.F) : (C.mvpolyPolyDef_12 c y).integrable_integral_eq_of_tendsto_lem = ∑ j,
    (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c j.castSucc)) (y.convex_measure_eq_lem_126 (-c j)) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c j.succ)) (y.convex_measure_eq_lem_126 (-c j))) := by
  have hm : PlacedTensorLiouville.mass_2 (C.matrixLinearDef_1292.Sub Unit) = ∑ j : Fin C.n, (matrixLinearDef_900 (C.c j.castSucc) - matrixLinearDef_900 (C.c j.succ)) := by
    rw [PlacedTensorLiouville.mass_2, convex_measure_eq_lem_1920, ← C.matrix_linear_le_lem_1688 (S := fun _ => ⊤) fun _ => le_top, convex_measure_prop_lem_942]
    simp only [top_inf_eq, up, low, matrix_mem_lem_262]
  have i := fun U j => FilteredRingGrading.integrable_le_lem_4 (L := M.Sub Unit) U (y.convex_measure_eq_lem_126 (-c j))
  simp only [FilteredRingGrading.integral_le_lem_134]
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    FilteredRingGrading.abs_integral_le_lem]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [convex_measure_eq_lem_6572, convex_measure_eq_lem_1920, convex_measure_prop_lem_942, hm, FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add, up, low,
      matrix_mem_lem_262, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  · exact fun j _ => (i _ j).sub (i _ j)

theorem convex_measure_eq_lem_1950 (c : Fin C.n → ℝ) (y : M.F) : (C.mvpolyPolyDef_12 c y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem - C.artinGaloisDef_40 c := by
  have t₁ := Fin.sum_univ_castSucc fun i => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c i)) y
  simp only [C.last, C.first, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul,
    add_zero] at t₁ t₂
  simp only [sum_eq_lem_336, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_3758, artinGaloisDef_40, up, low, matrix_mem_lem_262, convex_measure_eq_lem_1920, mul_sub,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem convex_measure_eq_lem_528 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.abelianHeightsDef_4 j (y.step a) ⊓ C.abelianHeightsDef_4 j (z.step b) ≤ C.abelianHeightsDef_4 j (y.step a ⊓ z.step b)) :
    C.mvpolyPolyDef_12 c y ⊞₂ C.mvpolyPolyDef_12 c' z = C.mvpolyPolyDef_12 (c + c') (y ⊞₂ z) := by
  refine FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) (le_of_eq ?_)
  · rw [convex_measure_eq_lem_6572, convex_measure_eq_lem_6572, convex_measure_eq_lem_6572, matrix_linear_eq_lem_132]
    refine C.matrix_linear_le_lem_1014 fun j =>
      (C.convex_measure_le_of_measurable_lem_48 j ((h j _ _).trans (C.convex_measure_le_of_measurable_lem_48 j (FilteredRingGrading.convex_measure_le_lem_2472 y z _ _)))).trans_eq ?_
    rw [matrix_linear_le_lem_278, Pi.add_apply, add_add_add_comm]
  · simp only [convex_measure_eq_lem_1950, FilteredRingGrading.convex_measure_eq_lem_1062, artinGaloisDef_40, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem convex_measure_le_lem_3388 (c c' : Fin C.n → ℝ) (y : M.F) : C.mvpolyPolyDef_12 c 0 ⊞₂ C.mvpolyPolyDef_12 c' y = C.mvpolyPolyDef_12 (c + c') y := by
  rw [C.convex_measure_eq_lem_528 c c' fun j a b => ?_, convex_measure_eq_lem_5090, convex_measure_eq_lem_2852]
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs <;> simp [C.matrix_linear_le_lem_2346, C.matrix_linear_eq_lem_4812, C.matrix_linear_le_lem_328, C.matrix_linear_le_lem_1452]

private def IsConvexMeasureLePred62 (j : Fin C.n) (S S' : M.Sub Unit) : ℝ :=
  matrixLinearDef_900 (C.abelianHeightsDef_4 j S) - matrixLinearDef_900 (C.abelianHeightsDef_4 j S ⊓ C.abelianHeightsDef_4 j S')
private theorem sum_le_lem_1316 (j : Fin C.n) (S S' : M.Sub Unit) : 0 ≤ C.IsConvexMeasureLePred62 j S S' :=
  sub_nonneg.2 (tendsto_mono_exists_lem_2.monotone inf_le_left)
private theorem sum_eq_lem_1918 (S S' : Fin C.n → M.Sub Unit) :
    ConvexMeasureNs2062.rel (C.card_le_lem_4 S) (C.card_le_lem_4 S') = ∑ j, C.IsConvexMeasureLePred62 j (S j) (S' j) := by
  rw [ConvexMeasureNs2062.rel, matrix_linear_eq_lem_132, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, matrix_linear_prop_lem_1754, matrix_linear_prop_lem_1754, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsConvexMeasureLePred62, C.matrix_linear_eq_lem_3848 (le_inf (C.matrix_linear_le_lem_1452 j _) (C.matrix_linear_le_lem_1452 j _))
    (inf_le_left.trans (C.matrix_linear_le_lem_328 j _))]
  ring
private theorem sum_le_lem_1226 (S S' : M.Sub Unit) : ∑ j, C.IsConvexMeasureLePred62 j S S' ≤ ConvexMeasureNs2062.rel S S' := by
  have e := C.sum_eq_lem_1918 (fun _ => S) (fun _ => S')
  rw [← matrix_linear_eq_lem_12830, ← matrix_linear_eq_lem_12830] at e
  rw [← e, ConvexMeasureNs2062.rel, ConvexMeasureNs2062.rel, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, matrix_linear_eq_lem_8872,
    ← C.matrix_linear_eq_lem_8872 (S ⊓ S')]
  exact sub_le_sub_left (tendsto_mono_exists_lem_2.monotone (le_inf ((C.convexMeasureDef_832 Unit).mono inf_le_left)
    ((C.convexMeasureDef_832 Unit).mono inf_le_right))) _

private theorem convex_measure_le_lem_1582 (c : Fin C.n → ℝ) (y y' : M.F) {r : ℝ} (hr : 0 ≤ r) :
    FilteredRingGrading.coeffAbsSumDef (C.mvpolyPolyDef_12 c y) (C.mvpolyPolyDef_12 c y') r ≤ FilteredRingGrading.coeffAbsSumDef y y' r := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ j, Measurable fun b => C.IsConvexMeasureLePred62 j (y.step b) (y'.step (b - r)) := fun j =>
    (Antitone.measurable fun a b h => tendsto_mono_exists_lem_2.monotone (C.convex_measure_le_of_measurable_lem_48 j (y.anti h))).sub
      (Antitone.measurable fun a b h => tendsto_mono_exists_lem_2.monotone
        (inf_le_inf (C.convex_measure_le_of_measurable_lem_48 j (y.anti h))
          (C.convex_measure_le_of_measurable_lem_48 j (y'.anti (sub_le_sub_right h r)))))
  have int : ∀ j, Integrable fun b => C.IsConvexMeasureLePred62 j (y.step b) (y'.step (b - r)) := fun j =>
    (FilteredRingGrading.integrable_integral_eq_lem_6 y y' r hr).mono' (measurable_exp_eq_of_cont_lem_2 j).aestronglyMeasurable (.of_forall fun b =>
      (Real.norm_of_nonneg (C.sum_le_lem_1316 _ _ _)).trans_le ((Finset.single_le_sum
        (fun i _ => C.sum_le_lem_1316 i _ _) (Finset.mem_univ j)).trans (C.sum_le_lem_1226 _ _)))
  simp only [FilteredRingGrading.coeffAbsSumDef, convex_measure_eq_lem_6572, sum_eq_lem_1918, sub_add_eq_add_sub]
  rw [integral_finsetSum, Finset.sum_congr rfl fun j _ => integral_add_right_eq_self
    (fun b => C.IsConvexMeasureLePred62 j (y.step b) (y'.step (b - r))) (c j),
    ← integral_finsetSum _ fun j _ => int j]
  · exact integral_mono (integrable_finsetSum _ fun j _ => int j) (FilteredRingGrading.integrable_integral_eq_lem_6 y y' r hr)
      fun b => C.sum_le_lem_1226 _ _
  · exact fun j _ => (int j).comp_add_right (c j)

theorem convex_measure_le_lem_3838 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.mvpolyPolyDef_12 c y) (C.mvpolyPolyDef_12 c y') ≤ dist y y' := by
  rw [FilteredRingGrading.integral_eq_lem_128, FilteredRingGrading.integral_eq_lem_128]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((FilteredRingGrading.integrable_eq_lem_38 _ _).add (FilteredRingGrading.integrable_eq_lem_38 _ _))
    ((FilteredRingGrading.integrable_eq_lem_38 y y').add (FilteredRingGrading.integrable_eq_lem_38 y' y)) measurableSet_Ioi
    fun r hr => add_le_add (C.convex_measure_le_lem_1582 c y y' hr.le) (C.convex_measure_le_lem_1582 c y' y hr.le)) zero_le_two)

theorem convex_measure_eq_zero_lem_824 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.mvpolyPolyDef_12 c z = 0 := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_eq_lem_6572, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs with ha
  · exact C.matrix_linear_le_lem_1688 fun j => by rw [up, matrix_mem_lem_262]; exact h j _ (by linarith)
  · exact C.abs_lt_lem_46 fun j => by rw [low, matrix_mem_lem_262]; exact h' j _ (by linarith)

end ConvexMeasureClassesNs

theorem convex_measure_exists_lem_216 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.ConvexMeasureClassesNs) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ norm_integral_eq_of_measurable_lem (C.mvpolyPolyDef_12 c V) ≤ η := by
  obtain ⟨W, fin, steps, sum_ne_zero_of_abs_lem⟩ := V.convex_measure_exists_lem_60 hη
  obtain ⟨n, β, mono, top, eq⟩ := FilteredRingGrading.convex_measure_le_lem_3354 fin
  let c : Fin (n + 2) → M.Sub Unit := fun i => if h : (i : ℕ) < n + 1 then W.step (β ⟨i, h⟩) else ⊥
  have anti : Antitone c := fun i j hij => by
    have := Fin.le_def.1 hij
    simp only [c]
    split_ifs <;> first | exact W.anti (mono.monotone hij) | exact bot_le | omega
  let C : M.ConvexMeasureClassesNs := ⟨n + 1, c, anti, by simpa [c] using top, by simp [c]⟩
  have h₁ : ∀ (j : Fin C.n) a, a ≤ β j → C.c j.castSucc ≤ W.step a := fun j a ha =>
    (dite_eq_left_of_eq_true (eq_true j.isLt)).trans_le (W.anti ha)
  have h₂ : ∀ (j : Fin C.n) a, β j < a → W.step a ≤ C.c j.succ := fun j a ha => by
    rw [eq a]
    refine iSup₂_le fun i hi => ?_
    have := Fin.lt_def.1 (mono.lt_iff_lt.1 (ha.trans_le hi))
    show _ ≤ c _
    simp only [c, Fin.val_succ]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact W.anti (mono.monotone (Fin.le_def.2 (by simp; omega)))
  refine ⟨C, β, fun j => ?_, ?_⟩
  · dsimp only [C, c]
    split_ifs
    exacts [steps _, .inr (.inl rfl)]
  · have := C.convex_measure_le_lem_3838 β V W
    rw [C.convex_measure_eq_zero_lem_824 h₁ h₂] at this
    exact this.trans sum_ne_zero_of_abs_lem.le

end ConvexMeasureNs826
end PlacedTensorLiouville
