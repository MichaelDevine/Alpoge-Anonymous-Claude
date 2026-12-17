module

public import Proofs.Measure.MeasurableMeasureIntegrable20
public import Proofs.General.AuxLeLemmas2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3727
open aux_sym_4209
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem aux_lt_lem_633 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1096 (μ : ℝ) : auxDef_10748 p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem aux_eq_lem_6923 (ht : 0 < t) (μ : ℝ) : auxDef_10748 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem aux_le_lem_3934 (ht : 0 < t) (hμ : 0 < μ) : t ≤ auxDef_10748 p t μ ∧ auxDef_10748 p t μ < p * t :=
  aux_eq_lem_6923 (p := p) ht μ ▸ AuxNs507.aux_sym_208 aux_lt_lem_633 ht hμ
theorem aux_eq_lem_2527 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    auxDef_10748 p t μ = μ * (p : ℝ) ^ n := by
  rw [aux_eq_lem_6923 ht, AuxNs507.aux_lem_392 aux_lt_lem_633 hμ (AuxNs507.aux_sym_208 aux_lt_lem_633 ht hμ) ⟨h₁, h₂⟩]
theorem aux_eq_lem_15442 (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : auxDef_10748 p t μ = μ := by
  simpa using aux_eq_lem_2527 (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem aux_eq_lem_1334 (hμ : 0 < μ) (ht : 0 ≤ t) : auxDef_10748 p t (p * μ) = auxDef_10748 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [aux_eq_zero_lem_1096, aux_eq_zero_lem_1096]
  have hp : (0 : ℝ) < p := one_pos.trans aux_lt_lem_633
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := AuxNs507.aux_sym_208 (aux_lt_lem_633 (p := p)) ht hμ
  rw [aux_eq_lem_6923 ht μ, ← e]
  exact aux_eq_lem_2527 ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem eventually_nhds_eq_lem_12 (ht : 0 < t) (hμ : 0 < μ) (h : auxDef_10748 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, auxDef_10748 p s μ = auxDef_10748 p t μ := by
  have hw := aux_le_lem_3934 (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, auxDef_10748 p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [aux_eq_lem_6923 ht] at h₁ h₂ ⊢
  exact aux_eq_lem_2527 hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurable_lem_57 {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => auxDef_10748 p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def auxDef_1133 (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - auxDef_10748 p t μ|
omit [Fact p.Prime] in
theorem aux_le_lem_6976 : 0 ≤ auxDef_1133 p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem aux_eq_lem_15618 : auxDef_1133 p t μ ^ 2 = ((p + 1) * t / 2 - auxDef_10748 p t μ) ^ 2 := sq_abs _
theorem aux_le_lem_3579 (ht : 0 ≤ t) (hμ : 0 < μ) : auxDef_1133 p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [auxDef_1133, aux_eq_zero_lem_1096]
  have hw := aux_le_lem_3934 (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem aux_le_lem_8407 (ht : 0 ≤ t) (hμ : 0 < μ) : auxDef_1133 p t μ ≤ (p + 1) / 2 * t :=
  (aux_le_lem_3579 ht hμ).trans (by linarith)
theorem aux_le_lem_5207 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : auxDef_1133 p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((aux_le_lem_8407 le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := aux_le_lem_3579 (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [auxDef_1133, aux_eq_lem_2527 ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem aux_le_lem_5494 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    auxDef_1133 p t μ ≤ auxDef_1133 p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [aux_le_lem_8407 (p := p) ht hμ, aux_le_lem_6976 (p := p) (t := 0) (μ := μ)]
  refine (aux_le_lem_5207 ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← aux_eq_lem_6923 hs, auxDef_1133, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem aux_le_lem_1018 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |auxDef_1133 p t μ - auxDef_1133 p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := aux_le_lem_5494 (p := p) hs ht hμ
  have h₂ := aux_le_lem_5494 (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem aux_le_lem_5588 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |auxDef_1133 p t μ ^ 2 - auxDef_1133 p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : auxDef_1133 p t μ + auxDef_1133 p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [aux_le_lem_8407 (p := p) ht hμ, aux_le_lem_8407 (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg aux_le_lem_6976 aux_le_lem_6976)]
  refine (mul_le_mul h (aux_le_lem_1018 hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem aux_eq_lem_2118 (hμ : 0 < μ) : auxDef_1133 p t μ = μ * auxDef_1133 p (t / μ) 1 := by
  have h : auxDef_10748 p t μ = μ * auxDef_10748 p (t / μ) 1 := by
    simp only [auxDef_10748, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [auxDef_1133, auxDef_1133, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem continuous_lem_62 (ht : 0 ≤ t) : ContinuousOn (auxDef_1133 p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => auxDef_1133 p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using aux_le_lem_1018 (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => aux_eq_lem_2118 hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem integral_eq_lem_25 (γ : aux_sym_4209 (p := p)) : γ.measureIntegralDef_2 m = ∫ μ, 2 * auxDef_1133 p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [measureIntegralDef_2, aux_eq_lem_15618]
include h
omit [Fact p.Prime] in
theorem integrable_of_measurable_lem_3 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem integrable_lem_76 (γ : aux_sym_4209 (p := p)) : Integrable (fun μ => 2 * auxDef_1133 p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (integrable_of_measurable_lem_3 h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurable_lem_57 hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ aux_le_lem_6976 ((aux_le_lem_8407 (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end aux_sym_4249.aux_sym_1256.AuxNs3727
