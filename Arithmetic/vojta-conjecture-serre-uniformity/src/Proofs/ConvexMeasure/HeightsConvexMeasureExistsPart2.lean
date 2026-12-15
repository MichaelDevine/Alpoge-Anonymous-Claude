module

public import Proofs.ConvexMeasure.HeightsSumMem1092
import Proofs.ConvexMeasure.ConvexMeasureNs1968ConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062 ConvexMeasureNs1968

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}

theorem convex_measure_exists_lem_306 (x : S.X) (β : ℝ) {ϱ : ℝ} (h_lt_hyp_82 : 0 < ϱ) : ∃ T, S.WittSubspaceNs282 T ∧
    (S.IsCoreArithmeticEqPred10 x).step (β + 2 * ϱ) ≤ S.IsSubmoduleIffPred T ∧ S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 x).step (β - ϱ) ∧
    ∀ z, S.matrixLinearDef_14.Top (P₀ R) z → S.convexMeasureDef_440 x z = S.D x →
      -(norm_integral_eq_of_measurable_lem z * √(val ((S.IsCoreArithmeticEqPred10 x).step (β - ϱ)) - val ((S.IsCoreArithmeticEqPred10 x).step (β + 2 * ϱ)))) ≤ S.ArtinGaloisNs2456 z T := by
  lift ϱ to ℝ≥0 using h_lt_hyp_82.le
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨ρ, convexMeasureDef_462, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.convex_measure_le_lem_1098 (tendsto_eq_of_abs_lem_6 ha) (sub_le_self β h_lt_hyp_82.le)
  have low := rep.convex_measure_le_of_tendsto_lem_34 (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendsto_eq_of_abs_lem_6 ha).add (tendsto_eq_of_abs_lem_6 hk')) (by linarith)
  obtain ⟨wittSubspaceDef_836, hm, matrix_linear_eq_zero_lem_1696⟩ := convex_measure_le_lem_1198 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.convex_measure_eventually_lem_86.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' matrix_linear_mem_of_val_lem_10 using fun i => convex_measure_le_lem_3962 (a i) (k i) (rep.1.fin i) (convexMeasureDef_462 i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := convex_measure_le_lem_1704 hm.1 h_lt_hyp_82 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (matrix_linear_mem_of_val_lem_10 i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.IsSubmoduleIffPred fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.IsSubmoduleIffPred fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have sum_ne_zero_of_abs_lem := (convex_measure_le_of_abs_lem_14 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (convex_measure_le_lem_2072 high) (convex_measure_le_lem_2072 low))) h_lt_hyp_82.le)
  have IsSumZmodLePred8 := (convex_measure_le_lem_628 wittSubspaceDef_836 _ z).trans (mul_le_mul_of_nonneg_right sum_ne_zero_of_abs_lem dist_nonneg)
  rw [tendsto_abs_le_lem_2] at IsSumZmodLePred8
  refine le_of_mul_le_mul_left ?_ h_lt_hyp_82
  rw [ArtinGaloisNs2456]
  linarith [matrix_linear_eq_zero_lem_1696 z top e]

private theorem WittSubspaceNs282.convex_measure_le_lem_4264 (h : S.WittSubspaceNs282 T) (top : S.matrixLinearDef_14.Top (P₀ R) z) : S.ArtinGaloisNs2456 z T ≤ 0 := by
  have le : S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 T) z ≤ S.D (S.core_arithmetic_eq_lem_154 T) := top _
  rw [ArtinGaloisNs2456]
  linarith [h.convex_measure_le_lem_1394]

private theorem WittSubspaceNs282.convex_measure_le_lem_2646 (h : S.WittSubspaceNs282 T) (z : S.X) : S.ArtinGaloisNs2456 z T - norm_integral_eq_of_measurable_lem z ≤ S.matrix_linear_le_lem_12 T := by
  have one : dist (S.core_arithmetic_eq_lem_154 T) 0 ≤ 1 := by
    refine (convex_measure_eq_lem_4810.norm_integral_eq_of_measurable_lem _).ge.trans (h.convex_measure_eq_lem_2004 ▸ (FilteredRingGrading.matrix_linear_le_lem_668 convex_measure_eq_lem_462 _).trans ?_)
    exact (sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _)).1 ((FilteredRingGrading.integral_eq_lem_300 _).trans_le ((FilteredRingGrading.convex_measure_le_lem_156 _).trans_eq convex_measure_eq_lem_462))
  have zero : S.convexMeasureDef_440 0 z = 0 := by simpa only [ConvexMeasureNs1358.zero_smul', NNReal.coe_zero, zero_mul] using tendsto_abs_le_lem_2 0 0 z
  have IsSumZmodLePred8 := (convex_measure_le_lem_628 (S.core_arithmetic_eq_lem_154 T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [ArtinGaloisNs2456]
  linarith

private theorem abs_eventually_lem_54 {T : ℕ → S.MatrixLinearNs1734} (tm : ∀ n, S.WittSubspaceNs282 (T n)) {s : S.ConvexMeasureStruct42}
    (lim : Tendsto (fun n => convexMeasureDef_34 (S.IsSubmoduleIffPred (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.matrix_linear_le_lem_12 (T n)) :
    ∃ V, S.WittSubspaceNs282 V ∧ S.IsSubmoduleIffPred V = s ∧ ∀ δ, Tendsto (fun n => S.matrix_linear_le_lem_12 (T n)) atTop (𝓝 δ) → S.matrix_linear_le_lem_12 V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := core_arithmetic_prop_lem_3372 R.U R.hU (fun n i =>
      dist (S.matrix_linear_le_lem_12 (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      convexMeasureDef_34 (T n i) (S.core_arithmetic_eq_zero_lem_8 s i) ≤ convexMeasureDef_34 (S.IsSubmoduleIffPred (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have sum_ne_zero_of_abs_lem := S.IrredStruct2.tendsto_eq_lem_616 (T n) (S.core_arithmetic_eq_zero_lem_8 s)
    rw [S.convex_measure_eq_lem_5514] at sum_ne_zero_of_abs_lem
    exact ((Metric.tendsto_nhds.1 (tm n).tendsto_eq_lem_156 _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (sum_ne_zero_of_abs_lem.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have h_step_hyp_56144 : S.WittSubspaceNs282 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.convex_measure_eventually_lem_86, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, h_step_hyp_56144, ?_, fun δ hδ => tendsto_nhds_unique h_step_hyp_56144.tendsto_eq_lem_156 ((hδ.comp top).congr_dist ?_)⟩
  · refine (convex_measure_eq_lem_270 (tendsto_nhds_unique (S.IrredStruct2.tendsto_eq_lem_616 _ (S.core_arithmetic_eq_zero_lem_8 s)) ?_)).trans (S.convex_measure_eq_lem_5514 s)
    exact squeeze_zero' (.of_forall fun _ => convex_measure_le_lem_3026 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

theorem matrix_linear_exists_of_submodule_norm_lem (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.IsCoreArithmeticEqPred10 x).step c)) β) {z₀ : S.X}
    (h₀ : S.matrixLinearDef_14.Top (P₀ R) z₀) (e₀ : S.convexMeasureDef_440 x z₀ = S.D x) : ∃ T, S.IsSubmoduleIffPred T = (S.IsCoreArithmeticEqPred10 x).step β ∧
    ∀ z, S.matrixLinearDef_14.Top (P₀ R) z → S.convexMeasureDef_440 x z = S.D x → S.CoreArithmeticNs236 z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => convex_measure_exists_lem_306 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.IsCoreArithmeticEqPred10 x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.IsCoreArithmeticEqPred10 x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have sum_ne_zero_of_abs_lem : ∀ n, convexMeasureDef_34 (S.IsSubmoduleIffPred (T n)) ((S.IsCoreArithmeticEqPred10 x).step β) ≤ ε n := fun n =>
    sub_le_sub (convex_measure_le_lem_2072 (sup_le (high n) ((S.IsCoreArithmeticEqPred10 x).anti (by linarith [pos n]))))
      (convex_measure_le_lem_2072 (le_inf (low n) ((S.IsCoreArithmeticEqPred10 x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (FilteredRingGrading.convex_measure_le_lem_4022 _)).trans ((FilteredRingGrading.convex_measure_le_lem_156 _).trans_eq convex_measure_eq_lem_462))
  obtain ⟨V, h_step_hyp_56144, cls, deg⟩ := abs_eventually_lem_54 tm (squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) sum_ne_zero_of_abs_lem hε)
    (C := 2 * norm_integral_eq_of_measurable_lem z₀) fun n => by
      linarith [(tm n).convex_measure_le_lem_2646 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨h_step_hyp_56144, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.ArtinGaloisNs2456 z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (norm_integral_eq_of_measurable_lem z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).convex_measure_le_lem_4264 top
  have convexMeasureDef_398 : Tendsto (fun n => S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 (T n)) z) atTop (𝓝 (S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (norm_integral_eq_of_measurable_lem z)))
    have close : dist (S.core_arithmetic_eq_lem_154 (T n)) (S.core_arithmetic_eq_lem_154 V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).convex_measure_le_lem_2354 h_step_hyp_56144).trans (cls ▸ sum_ne_zero_of_abs_lem n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem z)
    exact abs_sub_le_iff.2 ⟨(convex_measure_le_lem_628 _ _ z).trans this, (convex_measure_le_lem_628 _ _ z).trans (dist_comm (S.core_arithmetic_eq_lem_154 V) _ ▸ this)⟩
  rw [ArtinGaloisNs2456, deg _ (by simpa only [ArtinGaloisNs2456, add_sub_cancel_right] using psi.sub convexMeasureDef_398), zero_sub, neg_add_cancel]

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
