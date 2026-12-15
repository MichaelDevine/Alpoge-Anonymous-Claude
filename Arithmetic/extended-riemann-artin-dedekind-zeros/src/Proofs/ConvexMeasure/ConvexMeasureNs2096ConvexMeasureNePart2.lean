module

public import Proofs.MatrixLinear.MatrixLinearNs370DetNeZero
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
open CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_ne_zero_lem_80 (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem convex_measure_eq_zero_lem_894 (𝔟 : ConvexMeasureNs2026.MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : 0 ≤ 𝔟.matrix_linear_le_lem_12 := 𝔟.tendsto_le_lem_40

theorem convex_measure_le_lem_2296 (c : ConvexMeasureNs2026.CoreArithmeticNs2430 M) : 0 ≤ c.matrix_linear_le_lem_12 := c.tendsto_le_lem_40

theorem convex_measure_iff_lem_104 : ConvexMeasureNs2026.ConvexMeasureNs836 (0 : M.F) 0 := ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20

variable [Infinite K] (hM : M.mass_2 = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c)
  (U : Fin k → M.Sub Unit)

theorem sum_ne_zero_lem_54 (D : ConvexMeasureNs2026.Data2 M k) : D.PolynomialRingsLemmasNs (D.h hM) = (D.h hM).convexMeasureDef_492 (D.h hM) ∧ ∀ p ≠ 0,
    ConvexMeasureNs2026.ConvexMeasureNs836 ((D.h hM).convex_measure_eq_lem_120 p) D.PolynomialRingsNs1248 ∧ ((D.h hM).convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem ∧
      norm_integral_eq_of_measurable_lem ((D.h hM).convex_measure_eq_lem_120 p) ^ 2 = (D.h hM).convexMeasureDef_492 (D.h hM) :=
  ⟨D.convex_measure_eq_lem_2138, fun _ hp => ⟨D.convex_measure_eq_lem_882 hp, D.sum_eq_lem_2154 hp, (D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp).symm⟩⟩

abbrev sumDef_12 : ConvexMeasureNs2026.CoreArithmeticNs2430 M := (injDef_84 c hc U).h hM

theorem sum_eq_lem_1682 (s : K) : ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)).integrable_integral_eq_of_tendsto_lem = ∑ v, val (U v) := by
  exact ((sum_ne_zero_lem_54 hM (injDef_84 c hc U)).2 _ (convex_measure_ne_zero_lem_80 s)).2.1.trans
    (by simp [injDef_84, FilteredRingGrading.convex_measure_eq_lem_3758])

theorem convex_measure_eq_lem_3324 (s : K) :
    norm_integral_eq_of_measurable_lem ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)) ^ 2 = (sumDef_12 hM hc U).convexMeasureDef_492 (sumDef_12 hM hc U) :=
  ((sum_ne_zero_lem_54 hM _).2 _ (convex_measure_ne_zero_lem_80 s)).2.2

theorem convex_measure_eq_lem_2896 (s : K) : ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)).step 0 = ⊤ := by
  let E := injDef_84 c hc fun _ => (⊥ : M.Sub Unit)
  let E₀ := injDef_84 (c ∘ Fin.castLE k.zero_le) (hc.comp (Fin.castLE_injective _))
    fun _ => (⊥ : M.Sub Unit)
  have zero : E.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) = 0 := by
    have := ConvexMeasureNs2026.sum_eq_lem_1406 E₀ E (Fin.castLEEmb k.zero_le) 0 (fun v => v.elim0) (fun v => v.elim0)
      (fun _ _ => FilteredRingGrading.convex_measure_eq_zero_lem_478) (s, 1) 1 one_ne_zero
    simpa [ConvexMeasureNs2026.convex_measure_eq_zero_lem_1014 E₀ _ (convex_measure_ne_zero_lem_80 s)] using this
  have le : (E.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)).step 0 ≤ ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)).step 0 :=
    ConvexMeasureNs2026.MatrixLinearNs1896.mono_le_lem_2 (ConvexMeasureNs2026.convex_measure_le_lem_2064 E (injDef_84 c hc U) rfl (fun v a => by
      simp only [E, injDef_84, FilteredRingGrading.convex_measure_le_lem_1502]; split_ifs <;> simp) 0) (s, 1)
  rw [zero, FilteredRingGrading.convex_measure_ne_zero_lem_168] at le
  exact top_le_iff.1 (by simpa using le)

theorem convex_measure_eq_lem_4352 (s : K) {a : ℝ} (ha : (k : ℝ) < a) :
    ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)).step a = ⊥ := by
  have hI := (injDef_84 c hc U).convex_measure_eq_lem_882 (convex_measure_ne_zero_lem_80 s)
  have hR : (injDef_84 c hc U).PolynomialRingsNs1248 = k := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, injDef_84]
  rw [hR] at hI
  have hk : (k : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hI.1 a]
  exact eq_bot_iff.2 ((FilteredRingGrading.anti _ (by exact_mod_cast hk)).trans hI.2.2.le)

theorem sum_le_lem_794 (s : K) : norm_integral_eq_of_measurable_lem ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)) ^ 2 + (sumDef_12 hM hc U).matrix_linear_le_lem_12 ≤
    ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (U v)) ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (c v, 1)) := by
  have IsPolyCoeffNatDegLePred6 : (sumDef_12 hM hc U).convexMeasureDef_492 (sumDef_12 hM hc U) = ∑ v, (sumDef_12 hM hc U).matrixDef_630
      (ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K)) (FilteredRingGrading.propIndicator (U v)) 1 - (sumDef_12 hM hc U).matrix_linear_le_lem_12 :=
    (injDef_84 c hc U).convex_measure_eq_lem_2138.symm
  have node : ∀ v, (sumDef_12 hM hc U).matrixDef_630 (ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K)) (FilteredRingGrading.propIndicator (U v)) 1 ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (U v)) ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (c v, 1)) := fun v => by
    simpa [det_ne_zero_lem_110] using
      (ConvexMeasureNs2026.matrix_linear_le_lem_220 (det_inj_ne_zero_lem_2 (c v)) (sumDef_12 hM hc U) _ 1 (convex_measure_iff_lem_88 (U v))).2
  linarith [convex_measure_eq_lem_3324 hM hc U s,
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => node v]

theorem convex_measure_le_lem_2104 (v : Fin k) (s : K) :
    dist ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)) ((sumDef_12 hM hc (Function.update U v ⊥)).convex_measure_eq_lem_120 (s, 1)) ≤ 1 := by
  refine (ConvexMeasureNs2026.sum_le_lem_754 (injDef_84 c hc U) (injDef_84 c hc (Function.update U v ⊥)) rfl _
    (convex_measure_ne_zero_lem_80 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [injDef_84, Function.update_of_ne hw])
    (by simp)]
  simp only [injDef_84, Function.update_self]
  have sq : dist (FilteredRingGrading.propIndicator (U v)) (FilteredRingGrading.propIndicator ⊥) ^ 2 ≤ 1 := by
    rw [abs_le_lem_16, FilteredRingGrading.integral_eq_lem_300, FilteredRingGrading.integral_eq_lem_300, FilteredRingGrading.convex_measure_eq_lem_1918, inf_bot_eq, CoreArithmeticExtendNs4.val_bot, ← hM]
    have core_arithmetic_eq_lem_15176 : val (U v) ≤ M.mass_2 := FilteredRingGrading.convex_measure_le_lem_156 (U v)
    linarith
  nlinarith [dist_nonneg (x := FilteredRingGrading.propIndicator (U v)) (y := FilteredRingGrading.propIndicator ⊥)]

theorem convex_measure_eq_of_inj_lem_50 {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c)
    (U : Fin (k + 1) → M.Sub Unit) (v : Fin (k + 1)) (s : K) :
    (sumDef_12 hM hc (Function.update U v ⊥)).convex_measure_eq_lem_120 (s, 1) =
      (sumDef_12 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).convex_measure_eq_lem_120 (s, 1) := by
  have := ConvexMeasureNs2026.sum_eq_lem_1406 (injDef_84 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (injDef_84 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun _ => ⟨1, by simp [injDef_84]⟩)
    (fun w => by simp [injDef_84]) (fun w hw => ?_)
    (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by_contra fun h => hw (Fin.exists_succAbove_eq h)
    simp [injDef_84, FilteredRingGrading.convex_measure_eq_zero_lem_478]

theorem convex_measure_le_of_inj_lem_6 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit)
    (v : Fin k) (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)) ((sumDef_12 hM hc' U').convex_measure_eq_lem_120 (s, 1)) ≤ 2 := by
  cases k with
  | zero => exact v.elim0
  | succ n =>
    have statement_type_bridge : (sumDef_12 hM hc (Function.update U v ⊥)).convex_measure_eq_lem_120 (s, 1) =
        (sumDef_12 hM hc' (Function.update U' v ⊥)).convex_measure_eq_lem_120 (s, 1) := by
      rw [convex_measure_eq_of_inj_lem_50, convex_measure_eq_of_inj_lem_50]
      congr 2 <;> funext w
      exacts [(h _ (v.succAbove_ne w)).1, (h _ (v.succAbove_ne w)).2]
    have log_eventually_lem_8 : dist ((sumDef_12 hM hc (Function.update U v ⊥)).convex_measure_eq_lem_120 (s, 1)) ((sumDef_12 hM hc' U').convex_measure_eq_lem_120 (s, 1))
        ≤ 1 := by
      rw [statement_type_bridge, dist_comm]
      exact convex_measure_le_lem_2104 hM hc' U' v s
    exact (dist_triangle _ _ _).trans (by linarith [convex_measure_le_lem_2104 hM hc U v s])

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
