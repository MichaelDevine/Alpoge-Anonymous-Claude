module

public import Proofs.ConvexMeasure.ConvexMeasureNs1968ConvexMeasureEventuallyPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.ConvexMeasure.HeightsConvexMeasureLePart19

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1968
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x wittSubspaceDef_836 z : S.X} {y : ℕ → S.A.M.F} {T : S.MatrixLinearNs1734}
theorem convex_measure_le_lem_628 (x x' z : S.X) : S.convexMeasureDef_440 x z - S.convexMeasureDef_440 x' z ≤ dist x x' * Heights.norm_integral_eq_of_measurable_lem z :=
  S.matrixLinearDef_14.prop_fld_1890 _ z witt_subspace_eq_lem_2346.1 ▸ S.matrixLinearDef_14.convex_measure_le_lem_2522 witt_subspace_eq_lem_2346.1 x x' (S.matrixLinearDef_14.ν (P₀ R) z)

theorem tendsto_abs_le_lem_2 (t : ℝ≥0) (x z : S.X) : S.convexMeasureDef_440 (t • x) z = t * S.convexMeasureDef_440 x z :=
  S.matrixLinearDef_14.convex_measure_eq_lem_1024 _ t x _ witt_subspace_eq_lem_2346.1

theorem tendsto_eq_of_abs_lem_6 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  refine (zero_add β ▸ (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (.of_forall h)).add_const β).congr' ?_
  filter_upwards [CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hi
  field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']; ring

theorem convex_measure_le_lem_1704 (h : S.ConvexMeasureNs1540 y) {ϱ : ℝ} (h_lt_hyp_82 : 0 < ϱ) (word : ∀ i, S.A.ConvexMeasureNs104 (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) :
    S.WittSubspaceNs282 T ∧ -(ϱ * S.matrix_linear_le_lem_12 T) ≤ S.ht y := by
  obtain ⟨C, hC⟩ := h.height.bound
  have ev := (CoreArithmeticNs1618.convex_measure_eventually_lem_86 S).and (CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R)
  have tm : S.WittSubspaceNs282 T := ⟨word, C / ϱ, by
    filter_upwards [hC, ev] with i hi ⟨hl, matrix_eq_zero_lem_168⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (S.lam i : ℝ) ^ 2 * R.J i)
      (by positivity), neg_le, div_mul_eq_mul_div, le_div_iff₀ h_lt_hyp_82] at *
    nlinarith [(le i).trans ((le_abs_self _).trans hi)]⟩
  refine ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_eq_lem_156.const_mul ϱ).neg h.tendsto_le_lem_56.1 ?_⟩
  filter_upwards [ev] with i ⟨hl, matrix_eq_zero_lem_168⟩
  rw [le_div_iff₀ (by positivity)]
  convert le i using 1; field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']

theorem convex_measure_le_of_abs_lem_14 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0}
    (hm : S.CoreArithmeticNs42 (fun i => convexMeasureDef_708 (a i) (k i) (y i)) wittSubspaceDef_836.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.WittSubspaceNs282 fun i => (y i).step (j i)) :
    dist wittSubspaceDef_836 (ϱ • S.core_arithmetic_eq_lem_154 fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.IsSubmoduleIffPred fun i => (y i).step (a i)) -
        val (S.IsSubmoduleIffPred fun i => (y i).step (a i + k i))) := by
  have core_arithmetic_eq_lem_15176 := ((S.IrredStruct2.tendsto_eq_lem_292 fun i => (y i).step (a i)).sub
    (S.IrredStruct2.tendsto_eq_lem_292 fun i => (y i).step (a i + k i : ℝ))).sqrt
  have lim := ((tendsto_eq_of_abs_lem_6 hk).mul core_arithmetic_eq_lem_15176).add (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (c := 1)
    (.of_forall fun _ => abs_one.le))
  refine le_of_tendsto_of_tendsto (tendsto_eq_lem_344 hm tm.convex_measure_eq_lem_4712 ϱ) (by rwa [add_zero] at lim) ?_
  filter_upwards [CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hl
  have hb := abs_le_lem_1538 (a i) (k i) (y i) (CoreArithmeticNs1618.convex_measure_eq_lem_1214 _) (j := j i)
    (by exact_mod_cast (hj i).1) (by rw [NNReal.coe_natCast]; exact_mod_cast (hj i).2)
    (ϱ * S.lam i)
  simp only [convexMeasureDef_852, FilteredRingGrading.convex_measure_eq_lem_6644 (CoreArithmeticNs1618.convex_measure_eq_lem_1214 _), FilteredRingGrading.abs_eq_lem_792, smul_smul] at hb ⊢
  push_cast at hb ⊢; rw [div_mul_eq_mul_div, ← add_div]
  gcongr; linarith [hk i]

end PlacedTensorLiouville.Heights.ConvexMeasureNs1968
