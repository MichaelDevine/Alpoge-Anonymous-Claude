module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs264ConvexMeasureMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1174
open ConvexMeasureNs884
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}
theorem measurable_lt_lem_8 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem log_prime_eq_zero_lem_2 (μ : ℝ) : logPrimeDef_8 p 0 μ = 0 := by simp [logPrimeDef_8]
omit [Fact p.Prime] in
theorem log_le_lem_682 (ht : 0 < t) (μ : ℝ) :
    logPrimeDef_8 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by simp [logPrimeDef_8, ht.ne']
theorem convex_measure_le_lem_1618 (ht : 0 < t) (hμ : 0 < μ) : t ≤ logPrimeDef_8 p t μ ∧ logPrimeDef_8 p t μ < p * t := by
  rw [log_le_lem_682 ht]; exact CoreArithmeticNs264.convex_measure_mem_lem_12 measurable_lt_lem_8 ht hμ
theorem convex_measure_eq_lem_1166 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : logPrimeDef_8 p t μ = μ * (p : ℝ) ^ n := by
  rw [log_le_lem_682 ht, CoreArithmeticNs264.convex_measure_mem_lem_14 measurable_lt_lem_8 hμ (CoreArithmeticNs264.convex_measure_mem_lem_12 measurable_lt_lem_8 ht hμ) ⟨h₁, h₂⟩]
theorem convex_measure_eq_lem_7144 (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : logPrimeDef_8 p t μ = μ := by
  simpa using convex_measure_eq_lem_1166 (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem abs_lt_lem_44 (hμ : 0 < μ) (ht : 0 ≤ t) : logPrimeDef_8 p t (p * μ) = logPrimeDef_8 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [logPrimeDef_8]
  have hp : (0 : ℝ) < p := one_pos.trans measurable_lt_lem_8
  have h := convex_measure_le_lem_1618 ht (mul_pos hp hμ) (p := p)
  rw [log_le_lem_682 ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (convex_measure_eq_lem_1166 ht hμ h.1 h.2).symm
theorem convex_measure_eventually_lem_130 (ht : 0 < t) (hμ : 0 < μ) (h : logPrimeDef_8 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, logPrimeDef_8 p s μ = logPrimeDef_8 p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans measurable_lt_lem_8
  obtain ⟨h₁, h₂⟩ := convex_measure_le_lem_1618 ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [log_le_lem_682 ht] at hs this ⊢
  exact convex_measure_eq_lem_1166 h₀ hμ hs.2.le (by linarith)
omit [Fact p.Prime] in
theorem measurable_eq_lem_92 {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun μ => logPrimeDef_8 p (f μ) μ :=
  Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      ((hf.div measurable_id).log.div_const _).ceil))
def sumDef_72 (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - logPrimeDef_8 p t μ|
omit [Fact p.Prime] in
theorem prime_le_lem_66 : 0 ≤ sumDef_72 p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem convex_measure_le_lem_4108 : sumDef_72 p t μ ^ 2 = ((p + 1) * t / 2 - logPrimeDef_8 p t μ) ^ 2 := sq_abs _
theorem abs_le_lem_796 (ht : 0 ≤ t) (hμ : 0 < μ) : sumDef_72 p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [sumDef_72, logPrimeDef_8]
  obtain ⟨h₁, h₂⟩ := convex_measure_le_lem_1618 ht hμ (p := p)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem abs_le_lem_1950 (ht : 0 ≤ t) (hμ : 0 < μ) : sumDef_72 p t μ ≤ (p + 1) / 2 * t :=
  (abs_le_lem_796 ht hμ).trans (by linarith)
theorem abs_le_lem_1180 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    sumDef_72 p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [sumDef_72, logPrimeDef_8]; positivity
  have hp := measurable_lt_lem_8 (p := p)
  obtain ⟨h₁, h₂⟩ := convex_measure_le_lem_1618 ht hμ (p := p)
  have hx : 0 ≤ μ * (p : ℝ) ^ n := by positivity
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := CoreArithmeticNs264.core_arithmetic_le_lem_4392 hp hμ h
    rw [← log_le_lem_682 ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  · rw [sumDef_72, log_le_lem_682 ht]
  · have h₃ := CoreArithmeticNs264.core_arithmetic_le_lem_4392 hp hμ h
    rw [← log_le_lem_682 ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    have := le_mul_of_one_le_left (ht.le.trans h₁) hp.le
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
theorem abs_le_lem_1246 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    sumDef_72 p t μ ≤ sumDef_72 p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [abs_of_nonneg ht, sumDef_72, logPrimeDef_8] using abs_le_lem_1950 ht hμ
  have h := abs_sub_abs_le_abs_sub ((p + 1) * t / 2 - logPrimeDef_8 p s μ) ((p + 1) * s / 2 - logPrimeDef_8 p s μ)
  rw [show (p + 1) * t / 2 - logPrimeDef_8 p s μ - ((p + 1) * s / 2 - logPrimeDef_8 p s μ)
    = (p + 1) / 2 * (t - s) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)] at h
  have := abs_le_lem_1180 ht hμ ⌈Real.logb p (s / μ)⌉ (p := p)
  rw [← log_le_lem_682 hs] at this
  unfold sumDef_72 at *
  linarith
theorem abs_le_lem_254 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |sumDef_72 p t μ - sumDef_72 p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [abs_le_lem_1246 hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]; linarith [abs_le_lem_1246 ht hs hμ (p := p)]⟩
theorem abs_le_lem_1268 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |sumDef_72 p t μ ^ 2 - sumDef_72 p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (abs_le_lem_1950 ht hμ (p := p)) (abs_le_lem_1950 hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg prime_le_lem_66 prime_le_lem_66)]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (abs_le_lem_254 hs ht hμ) (abs_nonneg _)
          ((add_nonneg prime_le_lem_66 prime_le_lem_66).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem convex_measure_eq_lem_978 (hμ : 0 < μ) : sumDef_72 p t μ = μ * sumDef_72 p (t / μ) 1 := by
  have : (p + 1) * t / 2 - logPrimeDef_8 p t μ = μ * ((p + 1) * (t / μ) / 2 - logPrimeDef_8 p (t / μ) 1) := by
    simp only [logPrimeDef_8, div_one, div_eq_zero_iff, hμ.ne', or_false]
    split_ifs with h0
    · simp [h0]
    · field_simp
  rw [sumDef_72, sumDef_72, this, abs_mul, abs_of_pos hμ]
theorem cont_eq_lem_128 (ht : 0 ≤ t) : ContinuousOn (sumDef_72 p t) (Ioi 0) := by
  have hL : LipschitzOnWith (Real.toNNReal ((p + 1) / 2)) (sumDef_72 p · 1) (Ici 0) :=
    .of_dist_le_mul fun u hu v core_arithmetic_eq_lem_15176 => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact abs_le_lem_254 core_arithmetic_eq_lem_15176 hu one_pos
  exact (continuousOn_id.mul (hL.continuousOn.comp (continuousOn_const.div continuousOn_id
    fun _ hx => hx.ne') fun _ hx => div_nonneg ht hx.le)).congr fun μ hμ => convex_measure_eq_lem_978 hμ
section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem integrable_measurable_prime_le_lem (γ : ConvexMeasureNs884 (p := p)) : γ.integralDef_32 m = ∫ μ, 2 * sumDef_72 p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [ConvexMeasureNs884.integralDef_32, convex_measure_le_lem_4108]
include h
omit [Fact p.Prime] in
theorem integrable_prop_of_measurable_abs_lem {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f m :=
  .of_bound hf.aestronglyMeasurable C (by filter_upwards [mem_ae_iff.2 h] with μ hμ using hC μ hμ)
theorem integrable_eq_lem_182 (γ : ConvexMeasureNs884 (p := p)) :
    Integrable (fun μ => 2 * sumDef_72 p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨B, hB⟩ := γ.2.2
  have hγ := γ.2.1.coe_nnreal_real
  refine integrable_prop_of_measurable_abs_lem h (((continuous_abs.measurable.comp (((hγ.const_mul _).div_const _).sub
    (measurable_eq_lem_92 hγ))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ => ?_
  have := (abs_le_lem_1950 (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity))
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [prime_le_lem_66, this]
end Integral
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1174
