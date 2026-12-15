module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.GeneralPositionMeasurableIntegralLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem measurable_exists_lem_14 (x y : W.M.F) : dist x y ^ 2 = tensorLiouvilleDef_126 x x + tensorLiouvilleDef_126 y y - 2 * tensorLiouvilleDef_126 x y := by
  simp only [tensorLiouvilleDef_126, dist_self]
  ring

theorem convex_measure_le_of_measurable_lem_34 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h)
    (h_step_hyp_32836 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) : primeIntegralPrimeDef p f h ≤ primeIntegralPrimeDef p g h + √(primeIntegralPrimeDef_4 p g f) * √(primeIntegralPrimeDef p h h) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hd : Measurable fun μ => nndist (g μ) (f μ) := hg.nndist hf
  have hdb : ∃ C : ℝ≥0, ∀ μ, nndist (g μ) (f μ) ≤ C := ⟨B + A, fun μ => by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq]
    push_cast
    have h1 := NNReal.coe_le_coe.2 (hA μ)
    have h2 := NNReal.coe_le_coe.2 (hB μ)
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    rw [abs_le]; constructor <;> linarith⟩
  have key := AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition.convex_measure_le_of_measurable_lem_28 (p := p) hd hdb hh h_step_hyp_32836
  have h_diff_on_diff_hyp_6 : primeIntegralPrimeDef p (fun μ => nndist (g μ) (f μ)) (fun μ => nndist (g μ) (f μ)) = primeIntegralPrimeDef_4 p g f := by
    unfold primeIntegralPrimeDef primeIntegralPrimeDef_4
    congr 1
    funext μ
    rw [coe_nndist, NNReal.dist_eq, ← _root_.sq, sq_abs]
  rw [h_diff_on_diff_hyp_6] at key
  have core_arithmetic_le_lem_4728 := AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition.integrable_eq_of_measurable_lem_40 (p := p) hf ⟨A, hA⟩ hh h_step_hyp_32836
  have core_arithmetic_le_lem_2850 := AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition.integrable_eq_of_measurable_lem_40 (p := p) hg ⟨B, hB⟩ hh h_step_hyp_32836
  have core_arithmetic_le_lem_3670 := AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition.integrable_eq_of_measurable_lem_40 (p := p) hd hdb hh h_step_hyp_32836
  have hsub : primeIntegralPrimeDef p f h - primeIntegralPrimeDef p g h ≤ primeIntegralPrimeDef p (fun μ => nndist (g μ) (f μ)) h := by
    unfold primeIntegralPrimeDef
    rw [← integral_sub core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850]
    refine integral_mono (core_arithmetic_le_lem_4728.sub core_arithmetic_le_lem_2850) core_arithmetic_le_lem_3670 fun μ => ?_
    show (f μ : ℝ) * h μ - g μ * h μ ≤ (nndist (g μ) (f μ) : ℝ) * h μ
    have h1 : (f μ : ℝ) - g μ ≤ (nndist (g μ) (f μ) : ℝ) := by
      rw [coe_nndist, NNReal.dist_eq, abs_sub_comm]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg (h μ))
    have h3 : ((f μ : ℝ) - g μ) * h μ = (f μ : ℝ) * h μ - g μ * h μ := by ring
    linarith
  linarith

theorem sum_le_of_measurable_abs_lem {r : ℕ} (n : ℕ) {a b : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h_step_hyp_32836 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (wt : Fin (r + 1) → ℝ) {W : ℝ}
    (hW : ∀ i, |wt i| ≤ W) :
    ∑ i, wt i * ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) h ≤
      ∑ i, wt i * ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) h +
        (r + 1) * n * W * √(primeIntegralPrimeDef p h h) * √(∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (b i) (a i)) := by
  have h_step_hyp_47430 : MeasurableSet (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) := by unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80; exact measurableSet_Ioo
  have abs_eq_lem_1044 : ∀ c : AbsAbsStruct r, IsConvexMeasureEqPred56 n c → ∀ i j, Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i j)) := fun c hc i j =>
    ((hc i).1 j).indicator h_step_hyp_47430
  have hcb : ∀ c : AbsAbsStruct r, IsConvexMeasureEqPred56 n c → ∀ i j, ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i j) μ ≤ B := fun c hc i j => by
    obtain ⟨B, hB⟩ := (hc i).2.1
    refine ⟨B, fun μ => ?_⟩
    classical
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    rw [Set.indicator_apply]
    split_ifs
    exacts [hB j μ, by positivity]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (b i) (a i) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨C, hC⟩ : ∃ C, C = √(primeIntegralPrimeDef p h h) := ⟨_, rfl⟩
  rw [← hC]
  have val_fld_5594 : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have h_le_hyp_5272 : ∀ i j, 0 ≤ primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) := fun i j =>
    integral_nonneg fun μ => sq_nonneg _
  have hle : ∀ i, ∀ j ∈ Finset.range n, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) ≤ X := by
    intro i j hj
    rw [hX]
    calc primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) ≤ AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (b i) (a i) :=
          Finset.single_le_sum (f := fun j => primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)))
            (fun j _ => h_le_hyp_5272 i j) hj
      _ ≤ ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (b i) (a i) :=
          Finset.single_le_sum (f := fun i => AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (b i) (a i))
            (fun i _ => Finset.sum_nonneg fun j _ => h_le_hyp_5272 i j) (Finset.mem_univ i)
  have hΔ : ∀ i, ∀ j ∈ Finset.range n,
      |primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) h - primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) h| ≤ C * √X := by
    intro i j hj
    have h1 := convex_measure_le_of_measurable_lem_34 (p := p) (abs_eq_lem_1044 a ha i j) (hcb a ha i j) (abs_eq_lem_1044 b hb i j) (hcb b hb i j) hh h_step_hyp_32836
    have h2 := convex_measure_le_of_measurable_lem_34 (p := p) (abs_eq_lem_1044 b hb i j) (hcb b hb i j) (abs_eq_lem_1044 a ha i j) (hcb a ha i j) hh h_step_hyp_32836
    have hs : primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) = primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) := by
      unfold primeIntegralPrimeDef_4; congr 1; funext μ; ring
    rw [hs, ← hC] at h2
    rw [← hC] at h1
    have h3 : √(primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j))) ≤ √X := Real.sqrt_le_sqrt (hle i j hj)
    have h4 := mul_le_mul_of_nonneg_right h3 val_fld_5594
    rw [abs_le]; constructor <;> linarith
  have artin_galois_le_lem_3434 : ∀ i, wt i * ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i j)) h -
      wt i * ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) h ≤ W * (n * (C * √X)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hW i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hW i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hΔ i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => artin_galois_le_lem_3434 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem sum_eq_lem_2230 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a b : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) (v : Node2) :
    dist (IsAbsZmodPropPred8 S n a Z v) (IsAbsZmodPropPred8 S n b Z v) ^ 2 = ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (a i) (b i) := by
  have hE : MatrixLinearNs1134 fun o => Z o 0 := ((convex_measure_iff_lem_316 (E := fun i o => Z o i)).1 IsConvexMeasureExistsPred82).1 0
  rw [measurable_exists_lem_14, convex_measure_eq_lem_1360 S ha ha IsConvexMeasureExistsPred82 v, convex_measure_eq_lem_1360 S hb hb IsConvexMeasureExistsPred82 v, convex_measure_eq_lem_1360 S ha hb IsConvexMeasureExistsPred82 v]
  unfold primeSumPrimeDef
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_4504 S (ha i) (hb i) hE, measurable_exists_lem_14, AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S (ha i) (ha i) hE,
    AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S (hb i) (hb i) hE, AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S (ha i) (hb i) hE]

theorem sum_le_of_prime_lem_20 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : AbsAbsStruct r, IsConvexMeasureEqPred56 n a → IsConvexMeasureEqPred56 n b →
    sumPrimeDef_8 p n a ≤ sumPrimeDef_8 p n b + K * √(∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (b i) (a i)) := by
  refine ⟨(r + 1) * n * 1 * √(primeIntegralPrimeDef p (fun _ => 1) (fun _ => 1)), by positivity, fun a b ha hb => ?_⟩
  have hm : ∀ c : AbsAbsStruct r, sumPrimeDef_8 p n c =
      ∑ i, (1 : ℝ) * ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i j)) (fun _ => 1) := by
    intro c
    unfold sumPrimeDef_8 AnalyticZeroFree.Cone.mass_2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold primeIntegralPrimeDef_2 primeIntegralPrimeDef
    simp
  rw [hm a, hm b]
  exact sum_le_of_measurable_abs_lem n ha hb measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => 1) fun _ => by simp

theorem sum_le_of_prime_lem_44 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : AbsAbsStruct r, IsConvexMeasureEqPred56 n a → IsConvexMeasureEqPred56 n b →
    sumPrimeDef_10 p n a ≤ sumPrimeDef_10 p n b + K * √(∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (b i) (a i)) := by
  have h_step_hyp_47430 : MeasurableSet (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) := by unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80; exact measurableSet_Ioo
  have hh : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ : ℝ => μ.toNNReal) := measurable_real_toNNReal.indicator h_step_hyp_47430
  have h_step_hyp_32836 : ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := ⟨(p : ℝ≥0), fun μ => by
    classical
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    rw [Set.indicator_apply]
    split_ifs with hμ
    · rw [Real.toNNReal_le_iff_le_coe]
      have h2 : μ < p := by simp only [PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80, Set.mem_Ioo] at hμ; exact hμ.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      push_cast
      linarith
    · exact by positivity⟩
  refine ⟨(r + 1) * n * r * √(primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ : ℝ => μ.toNNReal) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ : ℝ => μ.toNNReal)),
    by positivity, fun a b ha hb => ?_⟩
  have hd : ∀ c : AbsAbsStruct r, sumPrimeDef_10 p n c = ∑ i, (2 * rho r i) *
      ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ : ℝ => μ.toNNReal) := by
    intro c
    unfold sumPrimeDef_10
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd a, hd b]
  refine sum_le_of_measurable_abs_lem n ha hb hh h_step_hyp_32836 _ fun i => ?_
  unfold rho
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
