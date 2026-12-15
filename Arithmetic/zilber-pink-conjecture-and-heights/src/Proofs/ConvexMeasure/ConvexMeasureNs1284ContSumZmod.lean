module
public import Proofs.ConvexMeasure.ConvexMeasureNs1284ConvexMeasureZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1284
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime]

def contSumZmodDef (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem zmod_eq_of_cont_lem_4 (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => (zmodZmodDef_106 N ω : ℝ) := by
  rw [Metric.continuous_iff]
  intro ω ε hε
  refine ⟨ε / (N.card + 1), by positivity, fun ω' h => ?_⟩
  rw [Real.dist_eq]
  have hc : (0 : ℝ) ≤ N.card := by positivity
  calc |(zmodZmodDef_106 N ω' : ℝ) - zmodZmodDef_106 N ω| ≤ ∑ v ∈ N, |(ω' v : ℝ) - ω v| := abs_sum_eq_zero_lem_14 N ω' ω
    _ ≤ ∑ _v ∈ N, ε / (N.card + 1) := Finset.sum_le_sum fun v _ => by
        have h' := (dist_le_pi_dist ω' ω v).trans_lt h
        rw [NNReal.dist_eq] at h'
        exact h'.le
    _ = N.card * (ε / (N.card + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem measurable_prop_of_zmod_lem (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (contSumZmodDef N d c) := by
  have hq : Measurable fun μ : ℝ => fun v => d v μ / μ.toNNReal :=
    Measurable.of_eval fun v => by exact (hd v).div measurable_real_toNNReal
  have hs : Measurable fun μ : ℝ => (zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal) : ℝ) :=
    (zmod_eq_of_cont_lem_4 N).measurable.comp hq
  have hsum : Measurable fun μ : ℝ => ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) :=
    Finset.measurable_sum _ fun v _ =>
      ((hd v).coe_nnreal_real.div_const 2).add (hc v).coe_nnreal_real
  unfold contSumZmodDef
  push_cast
  exact (measurable_const.mul (hsum.pow_const 2)).add
    (((measurable_real_toNNReal.coe_nnreal_real.mul hs).pow_const 2).div_const 2)

theorem convex_measure_le_of_zmod_lem_16 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (μ : ℝ) : 0 ≤ contSumZmodDef N d c μ := by
  unfold contSumZmodDef
  positivity

theorem card_le_of_zmod_lem_16 {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    {D C μ : ℝ} (hμ : μ ∈ Set.Ico 1 (p : ℝ)) (hD : ∀ v ∈ N, (d v μ : ℝ) ≤ D)
    (hC : ∀ v ∈ N, (c v μ : ℝ) ≤ C) :
    contSumZmodDef N d c μ ≤ 2 * (N.card * (D / 2 + C)) ^ 2 + (N.card * D) ^ 2 / 2 := by
  have hμ0 : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    linarith [hμ.1]
  have h1 : ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) ≤ N.card * (D / 2 + C) := by
    have := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => add_le_add (div_le_div_of_nonneg_right (hD v core_arithmetic_eq_lem_15176) (by norm_num : (0:ℝ) ≤ 2)) (hC v core_arithmetic_eq_lem_15176)
    simpa [mul_add] using this
  have h2 : ((μ.toNNReal * zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ N.card * D := by
    have h3 : μ.toNNReal * zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal) ≤ ∑ v ∈ N, d v μ := by
      calc μ.toNNReal * zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal)
          ≤ μ.toNNReal * ∑ v ∈ N, d v μ / μ.toNNReal := by gcongr; exact sum_le_lem_710 N _
        _ = ∑ v ∈ N, d v μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ hμ0
    calc ((μ.toNNReal * zmodZmodDef_106 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ ∑ v ∈ N, (d v μ : ℝ) := by
          exact_mod_cast h3
      _ ≤ ∑ _v ∈ N, D := Finset.sum_le_sum hD
      _ = N.card * D := by simp
  unfold contSumZmodDef
  have h0 : 0 ≤ ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) := by positivity
  have h4 := pow_le_pow_left₀ h0 h1 2
  have h5 := pow_le_pow_left₀ (NNReal.coe_nonneg _) h2 2
  linarith

theorem integrable_prop_of_zmod_lem {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) (N : Finset (OnePoint (ZMod p)))
    {d c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hd : ∀ v, ConvexMeasureNs1140 p (d v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v)) :
    Integrable (contSumZmodDef N d c) B.m := by
  choose complexAnalyticDef_62 h_le_hyp_4568 using fun v => (hd v).2
  choose CoreArithmeticNs966 h_compact_hyp_6 using fun v => (hc v).2
  refine Integrable.of_bound (measurable_prop_of_zmod_lem N (fun v => (hd v).1) fun v => (hc v).1).aestronglyMeasurable
    (2 * (N.card * ((∑ v ∈ N, (complexAnalyticDef_62 v : ℝ)) / 2 + ∑ v ∈ N, (CoreArithmeticNs966 v : ℝ))) ^ 2 +
      (N.card * ∑ v ∈ N, (complexAnalyticDef_62 v : ℝ)) ^ 2 / 2) ?_
  filter_upwards [integrable_prime_eq_zero_lem_2 B.convex_measure_eq_zero_lem_168] with μ hμ
  rw [Real.norm_of_nonneg (convex_measure_le_of_zmod_lem_16 N d c μ)]
  refine card_le_of_zmod_lem_16 hμ (fun v core_arithmetic_eq_lem_15176 => ?_) (fun v core_arithmetic_eq_lem_15176 => ?_)
  · calc (d v μ : ℝ) ≤ complexAnalyticDef_62 v := by exact_mod_cast h_le_hyp_4568 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (complexAnalyticDef_62 v : ℝ) := Finset.single_le_sum (f := fun v => (complexAnalyticDef_62 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) core_arithmetic_eq_lem_15176
  · calc (c v μ : ℝ) ≤ CoreArithmeticNs966 v := by exact_mod_cast h_compact_hyp_6 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (CoreArithmeticNs966 v : ℝ) := Finset.single_le_sum (f := fun v => (CoreArithmeticNs966 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) core_arithmetic_eq_lem_15176

theorem sum_mem_of_zmod_lem_24 (N : Finset (OnePoint (ZMod p))) {γ : ℝ → ℝ≥0} {I : Set ℝ}
    (hI : γ = I.indicator Real.toNNReal) (ω β : OnePoint (ZMod p) → ℝ≥0) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v μ, γ μ * d v μ = 0) (hc : ∀ v μ, γ μ * c v μ = 0) (μ : ℝ) :
    contSumZmodDef N (fun v => ω v • γ + d v) (fun v => β v • γ + c v) μ =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (zmodZmodDef_106 N ω : ℝ) ^ 2 / 2) *
        (γ μ * γ μ : ℝ) + contSumZmodDef N d c μ := by
  by_cases h : γ μ = 0
  · simp [contSumZmodDef, h]
  · have core_arithmetic_exists_lem_828 : ∀ v, d v μ = 0 := fun v => (mul_eq_zero.1 (hd v μ)).resolve_left h
    have hc0 : ∀ v, c v μ = 0 := fun v => (mul_eq_zero.1 (hc v μ)).resolve_left h
    have h_le_hyp_7870 : γ μ = μ.toNNReal := by
      rw [hI] at h ⊢
      by_cases hm : μ ∈ I
      · exact Set.indicator_of_mem hm _
      · exact absurd (Set.indicator_of_notMem hm _) h
    have hμ0 : μ.toNNReal ≠ 0 := h_le_hyp_7870 ▸ h
    have e1 : (fun v => (ω v • γ + d v) μ / μ.toNNReal) = ω := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, core_arithmetic_exists_lem_828, add_zero, h_le_hyp_7870]
      exact mul_div_cancel_right₀ _ hμ0
    have e2 : (fun v => d v μ / μ.toNNReal) = fun _ => 0 := by
      funext v
      simp [core_arithmetic_exists_lem_828]
    unfold contSumZmodDef
    rw [e1, e2, convex_measure_eq_zero_of_zmod_lem_42]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, core_arithmetic_exists_lem_828, hc0, add_zero, ← h_le_hyp_7870]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring

end AnalyticZeroFree.Cone.ConvexMeasureNs1284
