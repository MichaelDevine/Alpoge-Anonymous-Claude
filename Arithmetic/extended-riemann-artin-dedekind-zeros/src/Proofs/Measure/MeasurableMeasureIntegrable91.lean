module
public import Proofs.Measure.MeasureZmodPrime94

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4040
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime]

def nnrealDef_95 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * aux_sym_3839 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem zmod_continuous_of_finset_lem (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => (aux_sym_3839 N ω : ℝ) := by
  rw [Metric.continuous_iff]
  intro ω ε hε
  refine ⟨ε / (N.card + 1), by positivity, fun ω' h => ?_⟩
  rw [Real.dist_eq]
  have hc : (0 : ℝ) ≤ N.card := by positivity
  calc |(aux_sym_3839 N ω' : ℝ) - aux_sym_3839 N ω| ≤ ∑ v ∈ N, |(ω' v : ℝ) - ω v| := sum_le_lem_360 N ω' ω
    _ ≤ ∑ _v ∈ N, ε / (N.card + 1) := Finset.sum_le_sum fun v _ => by
        have h' := (dist_le_pi_dist ω' ω v).trans_lt h
        rw [NNReal.dist_eq] at h'
        exact h'.le
    _ = N.card * (ε / (N.card + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem measurable_of_zmod_nnreal_lem (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (nnrealDef_95 N d c) := by
  have hq : Measurable fun μ : ℝ => fun v => d v μ / μ.toNNReal :=
    Measurable.of_eval fun v => by exact (hd v).div measurable_real_toNNReal
  have hs : Measurable fun μ : ℝ => (aux_sym_3839 N (fun v => d v μ / μ.toNNReal) : ℝ) :=
    (zmod_continuous_of_finset_lem N).measurable.comp hq
  have hsum : Measurable fun μ : ℝ => ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) :=
    Finset.measurable_sum _ fun v _ =>
      ((hd v).coe_nnreal_real.div_const 2).add (hc v).coe_nnreal_real
  unfold nnrealDef_95
  push_cast
  exact (measurable_const.mul (hsum.pow_const 2)).add
    (((measurable_real_toNNReal.coe_nnreal_real.mul hs).pow_const 2).div_const 2)

theorem le_of_zmod_nnreal_lem_9 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (μ : ℝ) : 0 ≤ nnrealDef_95 N d c μ := by
  unfold nnrealDef_95
  positivity

theorem card_le_of_zmod_nnreal_lem_10 {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    {D C μ : ℝ} (hμ : μ ∈ Set.Ico 1 (p : ℝ)) (hD : ∀ v ∈ N, (d v μ : ℝ) ≤ D)
    (hC : ∀ v ∈ N, (c v μ : ℝ) ≤ C) :
    nnrealDef_95 N d c μ ≤ 2 * (N.card * (D / 2 + C)) ^ 2 + (N.card * D) ^ 2 / 2 := by
  have hμ0 : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    linarith [hμ.1]
  have h1 : ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) ≤ N.card * (D / 2 + C) := by
    have := Finset.sum_le_sum fun v aux_sym_6589 => add_le_add (div_le_div_of_nonneg_right (hD v aux_sym_6589) (by norm_num : (0:ℝ) ≤ 2)) (hC v aux_sym_6589)
    simpa [mul_add] using this
  have h2 : ((μ.toNNReal * aux_sym_3839 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ N.card * D := by
    have h3 : μ.toNNReal * aux_sym_3839 N (fun v => d v μ / μ.toNNReal) ≤ ∑ v ∈ N, d v μ := by
      calc μ.toNNReal * aux_sym_3839 N (fun v => d v μ / μ.toNNReal)
          ≤ μ.toNNReal * ∑ v ∈ N, d v μ / μ.toNNReal := by gcongr; exact sum_le_lem_209 N _
        _ = ∑ v ∈ N, d v μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ hμ0
    calc ((μ.toNNReal * aux_sym_3839 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ ∑ v ∈ N, (d v μ : ℝ) := by
          exact_mod_cast h3
      _ ≤ ∑ _v ∈ N, D := Finset.sum_le_sum hD
      _ = N.card * D := by simp
  unfold nnrealDef_95
  have h0 : 0 ≤ ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) := by positivity
  have h4 := pow_le_pow_left₀ h0 h1 2
  have h5 := pow_le_pow_left₀ (NNReal.coe_nonneg _) h2 2
  linarith

theorem integrable_of_zmod_nnreal_lem {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) (N : Finset (OnePoint (ZMod p)))
    {d c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hd : ∀ v, aux_sym_5666 p (d v)) (hc : ∀ v, aux_sym_5666 p (c v)) :
    Integrable (nnrealDef_95 N d c) B.m := by
  choose aux_sym_4596 h_step_16601 using fun v => (hd v).2
  choose aux_sym_2428 h_step_10688 using fun v => (hc v).2
  refine Integrable.of_bound (measurable_of_zmod_nnreal_lem N (fun v => (hd v).1) fun v => (hc v).1).aestronglyMeasurable
    (2 * (N.card * ((∑ v ∈ N, (aux_sym_4596 v : ℝ)) / 2 + ∑ v ∈ N, (aux_sym_2428 v : ℝ))) ^ 2 +
      (N.card * ∑ v ∈ N, (aux_sym_4596 v : ℝ)) ^ 2 / 2) ?_
  filter_upwards [aux_mem_lem_1392 B.aux_eq_zero_lem_292] with μ hμ
  rw [Real.norm_of_nonneg (le_of_zmod_nnreal_lem_9 N d c μ)]
  refine card_le_of_zmod_nnreal_lem_10 hμ (fun v aux_sym_6589 => ?_) (fun v aux_sym_6589 => ?_)
  · calc (d v μ : ℝ) ≤ aux_sym_4596 v := by exact_mod_cast h_step_16601 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (aux_sym_4596 v : ℝ) := Finset.single_le_sum (f := fun v => (aux_sym_4596 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) aux_sym_6589
  · calc (c v μ : ℝ) ≤ aux_sym_2428 v := by exact_mod_cast h_step_10688 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (aux_sym_2428 v : ℝ) := Finset.single_le_sum (f := fun v => (aux_sym_2428 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) aux_sym_6589

theorem sum_mem_of_zmod_nnreal_lem_3 (N : Finset (OnePoint (ZMod p))) {γ : ℝ → ℝ≥0} {I : Set ℝ}
    (hI : γ = I.indicator Real.toNNReal) (ω β : OnePoint (ZMod p) → ℝ≥0) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v μ, γ μ * d v μ = 0) (hc : ∀ v μ, γ μ * c v μ = 0) (μ : ℝ) :
    nnrealDef_95 N (fun v => ω v • γ + d v) (fun v => β v • γ + c v) μ =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (aux_sym_3839 N ω : ℝ) ^ 2 / 2) *
        (γ μ * γ μ : ℝ) + nnrealDef_95 N d c μ := by
  by_cases h : γ μ = 0
  · simp [nnrealDef_95, h]
  · have aux_sym_6653 : ∀ v, d v μ = 0 := fun v => (mul_eq_zero.1 (hd v μ)).resolve_left h
    have hc0 : ∀ v, c v μ = 0 := fun v => (mul_eq_zero.1 (hc v μ)).resolve_left h
    have h_step_28165 : γ μ = μ.toNNReal := by
      rw [hI] at h ⊢
      by_cases hm : μ ∈ I
      · exact Set.indicator_of_mem hm _
      · exact absurd (Set.indicator_of_notMem hm _) h
    have hμ0 : μ.toNNReal ≠ 0 := h_step_28165 ▸ h
    have e1 : (fun v => (ω v • γ + d v) μ / μ.toNNReal) = ω := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_6653, add_zero, h_step_28165]
      exact mul_div_cancel_right₀ _ hμ0
    have e2 : (fun v => d v μ / μ.toNNReal) = fun _ => 0 := by
      funext v
      simp [aux_sym_6653]
    unfold nnrealDef_95
    rw [e1, e2, eq_zero_of_zmod_finset_lem_2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_6653, hc0, add_zero, ← h_step_28165]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring

end aux_sym_9833.Cone.AuxNs4040
