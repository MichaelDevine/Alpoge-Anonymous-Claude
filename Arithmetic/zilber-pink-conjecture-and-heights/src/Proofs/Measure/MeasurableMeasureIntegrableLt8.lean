module

public import Proofs.Measure.MeasurableMeasureIntegrable98
public import Proofs.General.AuxLeLemmas161

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3727
open aux_sym_4209
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}
theorem aux_lt_lem_633 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1096 (μ : ℝ) : auxDef_10748 p 0 μ = 0 := by simp [auxDef_10748]
omit [Fact p.Prime] in
theorem aux_eq_lem_6923 (ht : 0 < t) (μ : ℝ) :
    auxDef_10748 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by simp [auxDef_10748, ht.ne']
theorem aux_le_lem_3934 (ht : 0 < t) (hμ : 0 < μ) : t ≤ auxDef_10748 p t μ ∧ auxDef_10748 p t μ < p * t := by
  rw [aux_eq_lem_6923 ht]; exact AuxNs507.aux_sym_208 aux_lt_lem_633 ht hμ
theorem aux_eq_lem_2527 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : auxDef_10748 p t μ = μ * (p : ℝ) ^ n := by
  rw [aux_eq_lem_6923 ht, AuxNs507.aux_lem_392 aux_lt_lem_633 hμ (AuxNs507.aux_sym_208 aux_lt_lem_633 ht hμ) ⟨h₁, h₂⟩]
theorem aux_eq_lem_15442 (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : auxDef_10748 p t μ = μ := by
  simpa using aux_eq_lem_2527 (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem aux_eq_lem_1334 (hμ : 0 < μ) (ht : 0 ≤ t) : auxDef_10748 p t (p * μ) = auxDef_10748 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [auxDef_10748]
  have hp : (0 : ℝ) < p := one_pos.trans aux_lt_lem_633
  have h := aux_le_lem_3934 ht (mul_pos hp hμ) (p := p)
  rw [aux_eq_lem_6923 ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (aux_eq_lem_2527 ht hμ h.1 h.2).symm
theorem eventually_nhds_eq_lem_12 (ht : 0 < t) (hμ : 0 < μ) (h : auxDef_10748 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, auxDef_10748 p s μ = auxDef_10748 p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans aux_lt_lem_633
  obtain ⟨h₁, h₂⟩ := aux_le_lem_3934 ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [aux_eq_lem_6923 ht] at hs this ⊢
  exact aux_eq_lem_2527 h₀ hμ hs.2.le (by linarith)
omit [Fact p.Prime] in
theorem measurable_lem_57 {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun μ => auxDef_10748 p (f μ) μ :=
  Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      ((hf.div measurable_id).log.div_const _).ceil))
def auxDef_1133 (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - auxDef_10748 p t μ|
omit [Fact p.Prime] in
theorem aux_le_lem_6976 : 0 ≤ auxDef_1133 p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem aux_eq_lem_15618 : auxDef_1133 p t μ ^ 2 = ((p + 1) * t / 2 - auxDef_10748 p t μ) ^ 2 := sq_abs _
theorem aux_le_lem_3579 (ht : 0 ≤ t) (hμ : 0 < μ) : auxDef_1133 p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [auxDef_1133, auxDef_10748]
  obtain ⟨h₁, h₂⟩ := aux_le_lem_3934 ht hμ (p := p)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem aux_le_lem_8407 (ht : 0 ≤ t) (hμ : 0 < μ) : auxDef_1133 p t μ ≤ (p + 1) / 2 * t :=
  (aux_le_lem_3579 ht hμ).trans (by linarith)
theorem aux_le_lem_5207 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    auxDef_1133 p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [auxDef_1133, auxDef_10748]; positivity
  have hp := aux_lt_lem_633 (p := p)
  obtain ⟨h₁, h₂⟩ := aux_le_lem_3934 ht hμ (p := p)
  have hx : 0 ≤ μ * (p : ℝ) ^ n := by positivity
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := AuxNs507.aux_le_lem_6783 hp hμ h
    rw [← aux_eq_lem_6923 ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  · rw [auxDef_1133, aux_eq_lem_6923 ht]
  · have h₃ := AuxNs507.aux_le_lem_6783 hp hμ h
    rw [← aux_eq_lem_6923 ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    have := le_mul_of_one_le_left (ht.le.trans h₁) hp.le
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
theorem aux_le_lem_5494 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    auxDef_1133 p t μ ≤ auxDef_1133 p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [abs_of_nonneg ht, auxDef_1133, auxDef_10748] using aux_le_lem_8407 ht hμ
  have h := abs_sub_abs_le_abs_sub ((p + 1) * t / 2 - auxDef_10748 p s μ) ((p + 1) * s / 2 - auxDef_10748 p s μ)
  rw [show (p + 1) * t / 2 - auxDef_10748 p s μ - ((p + 1) * s / 2 - auxDef_10748 p s μ)
    = (p + 1) / 2 * (t - s) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)] at h
  have := aux_le_lem_5207 ht hμ ⌈Real.logb p (s / μ)⌉ (p := p)
  rw [← aux_eq_lem_6923 hs] at this
  unfold auxDef_1133 at *
  linarith
theorem aux_le_lem_1018 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |auxDef_1133 p t μ - auxDef_1133 p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [aux_le_lem_5494 hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]; linarith [aux_le_lem_5494 ht hs hμ (p := p)]⟩
theorem aux_le_lem_5588 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |auxDef_1133 p t μ ^ 2 - auxDef_1133 p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (aux_le_lem_8407 ht hμ (p := p)) (aux_le_lem_8407 hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg aux_le_lem_6976 aux_le_lem_6976)]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (aux_le_lem_1018 hs ht hμ) (abs_nonneg _)
          ((add_nonneg aux_le_lem_6976 aux_le_lem_6976).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem aux_eq_lem_2118 (hμ : 0 < μ) : auxDef_1133 p t μ = μ * auxDef_1133 p (t / μ) 1 := by
  have : (p + 1) * t / 2 - auxDef_10748 p t μ = μ * ((p + 1) * (t / μ) / 2 - auxDef_10748 p (t / μ) 1) := by
    simp only [auxDef_10748, div_one, div_eq_zero_iff, hμ.ne', or_false]
    split_ifs with h0
    · simp [h0]
    · field_simp
  rw [auxDef_1133, auxDef_1133, this, abs_mul, abs_of_pos hμ]
theorem continuous_lem_62 (ht : 0 ≤ t) : ContinuousOn (auxDef_1133 p t) (Ioi 0) := by
  have hL : LipschitzOnWith (Real.toNNReal ((p + 1) / 2)) (auxDef_1133 p · 1) (Ici 0) :=
    .of_dist_le_mul fun u hu v aux_sym_6589 => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact aux_le_lem_1018 aux_sym_6589 hu one_pos
  exact (continuousOn_id.mul (hL.continuousOn.comp (continuousOn_const.div continuousOn_id
    fun _ hx => hx.ne') fun _ hx => div_nonneg ht hx.le)).congr fun μ hμ => aux_eq_lem_2118 hμ
section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem integral_eq_lem_25 (γ : aux_sym_4209 (p := p)) : γ.measureIntegralDef_2 m = ∫ μ, 2 * auxDef_1133 p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [aux_sym_4209.measureIntegralDef_2, aux_eq_lem_15618]
include h
omit [Fact p.Prime] in
theorem integrable_of_measurable_lem_3 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f m :=
  .of_bound hf.aestronglyMeasurable C (by filter_upwards [mem_ae_iff.2 h] with μ hμ using hC μ hμ)
theorem integrable_lem_76 (γ : aux_sym_4209 (p := p)) :
    Integrable (fun μ => 2 * auxDef_1133 p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨B, hB⟩ := γ.2.2
  have hγ := γ.2.1.coe_nnreal_real
  refine integrable_of_measurable_lem_3 h (((continuous_abs.measurable.comp (((hγ.const_mul _).div_const _).sub
    (measurable_lem_57 hγ))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ => ?_
  have := (aux_le_lem_8407 (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity))
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [aux_le_lem_6976, this]
end Integral
end aux_sym_4249.aux_sym_1256.AuxNs3727
