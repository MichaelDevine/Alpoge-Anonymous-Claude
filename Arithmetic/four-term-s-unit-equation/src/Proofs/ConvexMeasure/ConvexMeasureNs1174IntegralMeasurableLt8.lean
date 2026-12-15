module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884
public import Proofs.CoreArithmetic.CoreArithmeticNs264ConvexMeasureMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1174
open ConvexMeasureNs884
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem measurable_lt_lem_8 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem log_prime_eq_zero_lem_2 (μ : ℝ) : logPrimeDef_8 p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem log_le_lem_682 (ht : 0 < t) (μ : ℝ) : logPrimeDef_8 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem convex_measure_le_lem_1618 (ht : 0 < t) (hμ : 0 < μ) : t ≤ logPrimeDef_8 p t μ ∧ logPrimeDef_8 p t μ < p * t :=
  log_le_lem_682 (p := p) ht μ ▸ CoreArithmeticNs264.convex_measure_mem_lem_12 measurable_lt_lem_8 ht hμ
theorem convex_measure_eq_lem_1166 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    logPrimeDef_8 p t μ = μ * (p : ℝ) ^ n := by
  rw [log_le_lem_682 ht, CoreArithmeticNs264.convex_measure_mem_lem_14 measurable_lt_lem_8 hμ (CoreArithmeticNs264.convex_measure_mem_lem_12 measurable_lt_lem_8 ht hμ) ⟨h₁, h₂⟩]
theorem convex_measure_eq_lem_7144 (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : logPrimeDef_8 p t μ = μ := by
  simpa using convex_measure_eq_lem_1166 (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem abs_lt_lem_44 (hμ : 0 < μ) (ht : 0 ≤ t) : logPrimeDef_8 p t (p * μ) = logPrimeDef_8 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [log_prime_eq_zero_lem_2, log_prime_eq_zero_lem_2]
  have hp : (0 : ℝ) < p := one_pos.trans measurable_lt_lem_8
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := CoreArithmeticNs264.convex_measure_mem_lem_12 (measurable_lt_lem_8 (p := p)) ht hμ
  rw [log_le_lem_682 ht μ, ← e]
  exact convex_measure_eq_lem_1166 ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem convex_measure_eventually_lem_130 (ht : 0 < t) (hμ : 0 < μ) (h : logPrimeDef_8 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, logPrimeDef_8 p s μ = logPrimeDef_8 p t μ := by
  have hw := convex_measure_le_lem_1618 (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, logPrimeDef_8 p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [log_le_lem_682 ht] at h₁ h₂ ⊢
  exact convex_measure_eq_lem_1166 hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurable_eq_lem_92 {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => logPrimeDef_8 p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def sumDef_72 (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - logPrimeDef_8 p t μ|
omit [Fact p.Prime] in
theorem prime_le_lem_66 : 0 ≤ sumDef_72 p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem convex_measure_le_lem_4108 : sumDef_72 p t μ ^ 2 = ((p + 1) * t / 2 - logPrimeDef_8 p t μ) ^ 2 := sq_abs _
theorem abs_le_lem_796 (ht : 0 ≤ t) (hμ : 0 < μ) : sumDef_72 p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [sumDef_72, log_prime_eq_zero_lem_2]
  have hw := convex_measure_le_lem_1618 (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem abs_le_lem_1950 (ht : 0 ≤ t) (hμ : 0 < μ) : sumDef_72 p t μ ≤ (p + 1) / 2 * t :=
  (abs_le_lem_796 ht hμ).trans (by linarith)
theorem abs_le_lem_1180 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : sumDef_72 p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((abs_le_lem_1950 le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := abs_le_lem_796 (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [sumDef_72, convex_measure_eq_lem_1166 ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem abs_le_lem_1246 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    sumDef_72 p t μ ≤ sumDef_72 p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [abs_le_lem_1950 (p := p) ht hμ, prime_le_lem_66 (p := p) (t := 0) (μ := μ)]
  refine (abs_le_lem_1180 ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← log_le_lem_682 hs, sumDef_72, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem abs_le_lem_254 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |sumDef_72 p t μ - sumDef_72 p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := abs_le_lem_1246 (p := p) hs ht hμ
  have h₂ := abs_le_lem_1246 (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem abs_le_lem_1268 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |sumDef_72 p t μ ^ 2 - sumDef_72 p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : sumDef_72 p t μ + sumDef_72 p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [abs_le_lem_1950 (p := p) ht hμ, abs_le_lem_1950 (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg prime_le_lem_66 prime_le_lem_66)]
  refine (mul_le_mul h (abs_le_lem_254 hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem convex_measure_eq_lem_978 (hμ : 0 < μ) : sumDef_72 p t μ = μ * sumDef_72 p (t / μ) 1 := by
  have h : logPrimeDef_8 p t μ = μ * logPrimeDef_8 p (t / μ) 1 := by
    simp only [logPrimeDef_8, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [sumDef_72, sumDef_72, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem cont_eq_lem_128 (ht : 0 ≤ t) : ContinuousOn (sumDef_72 p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => sumDef_72 p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using abs_le_lem_254 (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => convex_measure_eq_lem_978 hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem integrable_measurable_prime_le_lem (γ : ConvexMeasureNs884 (p := p)) : γ.integralDef_32 m = ∫ μ, 2 * sumDef_72 p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [integralDef_32, convex_measure_le_lem_4108]
include h
omit [Fact p.Prime] in
theorem integrable_prop_of_measurable_abs_lem {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem integrable_eq_lem_182 (γ : ConvexMeasureNs884 (p := p)) : Integrable (fun μ => 2 * sumDef_72 p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (integrable_prop_of_measurable_abs_lem h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurable_eq_lem_92 hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ prime_le_lem_66 ((abs_le_lem_1950 (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1174
