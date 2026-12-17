module

public import Proofs.Measure.MeasurableMeasureIntegrableLt3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3727
open aux_sym_4209
variable {p : ℕ} [Fact p.Prime]

theorem i_union_eq_lem_10 {l : ℝ} (hl : 0 < l) : {μ | auxDef_10748 p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := fun μ hμ => by
  have hp : (p : ℝ) ≠ 0 := (one_pos.trans aux_lt_lem_633).ne'
  rw [mem_ofPred, aux_eq_lem_6923 hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rw [mem_singleton_iff, zpow_neg, eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hp), hμ]

theorem nnreal_of_measure_lem (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬measureNnrealDef p m l}.Countable := by
  have hp : (p : ℝ) ≠ 0 := (one_pos.trans aux_lt_lem_633).ne'
  have hA : {x : ℝ | 0 < m {y | id y = x}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  have hn : ∀ n : ℤ, ((fun l : ℝ≥0 => (l : ℝ) * (p : ℝ) ^ n) ⁻¹' {x : ℝ | 0 < m {y | id y = x}}).Countable :=
    fun n => hA.preimage fun l l' e => NNReal.eq (mul_right_cancel₀ (zpow_ne_zero n hp) e)
  refine ((countable_singleton 0).union (countable_iUnion hn)).mono fun l hl => ?_
  by_contra hc
  simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_preimage, mem_ofPred, not_or, not_exists, not_lt,
    nonpos_iff_eq_zero] at hc
  have hl₀ : 0 < l := pos_iff_ne_zero.2 hc.1
  exact hl ⟨hl₀, measure_mono_null (i_union_eq_lem_10 hl₀) (measure_iUnion_null hc.2)⟩

def nnrealDef_92 (p : ℕ) (l g ε : ℝ≥0) (μ : ℝ) : ℝ :=
  (2 * auxDef_1133 p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * auxDef_1133 p (l - ε * g : ℝ≥0) μ ^ 2 - 2 * (2 * auxDef_1133 p l μ ^ 2)) / ε

theorem tendsto_nhds_of_nnreal_lem_8 {l : ℝ≥0} (hl : 0 < l) (g : ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (h : auxDef_10748 p l μ ≠ l) :
    Tendsto (fun ε => nnrealDef_92 p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have hc := eventually_nhds_eq_lem_12 (p := p) (NNReal.coe_pos.2 hl) hμ h
  have t₀ : Tendsto (fun ε : ℝ≥0 => ε * g) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (zero_mul g)
  have t₁ : Tendsto (fun ε : ℝ≥0 => ((l + ε * g : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 l) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₂ : Tendsto (fun ε : ℝ≥0 => ((l - ε * g : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 l) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₃ : Tendsto (fun ε : ℝ≥0 => ((p + 1) * g : ℝ) ^ 2 * ε) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine (t₃.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (t₁.eventually hc), nhdsWithin_le_nhds (t₂.eventually hc),
    nhdsWithin_le_nhds (t₀.eventually (gt_mem_nhds hl))] with ε hε h₁ h₂ h₃
  have hε' : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 hε).ne'
  rw [nnrealDef_92, aux_eq_lem_15618, aux_eq_lem_15618, aux_eq_lem_15618, h₁, h₂, NNReal.coe_sub h₃.le]
  push_cast
  field_simp
  ring

theorem le_of_nnreal_lem_126 (l : ℝ≥0) {g C ε : ℝ≥0} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1) {μ : ℝ} (hμ : 0 < μ) :
    |nnrealDef_92 p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have h_step_52735 : ε * g ≤ ε * C := mul_le_mul_right hg ε
  have hC : ε * g ≤ C := (mul_le_of_le_one_left zero_le hε₁).trans hg
  have key : ∀ t : ℝ≥0, t ≤ l + ε * g → l ≤ t + ε * g →
      |auxDef_1133 p t μ ^ 2 - auxDef_1133 p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * C) * ε := fun t h₁ h₂ => by
    have h₁' : (t : ℝ) ≤ l + ε * g := by exact_mod_cast h₁
    have h₂' : (l : ℝ) ≤ t + ε * g := by exact_mod_cast h₂
    have h₃ : (ε : ℝ) * g ≤ ε * C := by exact_mod_cast h_step_52735
    have h₄ : (ε : ℝ) * g ≤ C := by exact_mod_cast hC
    refine (aux_le_lem_5588 l.coe_nonneg t.coe_nonneg hμ).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      (by positivity)) (by positivity)
  have h₁ := abs_le.1 (key (l + ε * g) le_rfl (le_self_add.trans le_self_add))
  have h₂ := abs_le.1 (key (l - ε * g) (tsub_le_self.trans le_self_add) le_tsub_add)
  rw [nnrealDef_92, abs_div, NNReal.abs_eq, div_le_iff₀ (NNReal.coe_pos.2 hε)]
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

theorem tendsto_nhds_of_measure_lem_2 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ≥0}
    (hl : measureNnrealDef p m l) (γ : aux_sym_4209 (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((const l).add (γ.smul ε)).measureIntegralDef_2 m + ((const l).aux_decl_180 (γ.smul ε)).measureIntegralDef_2 m -
      2 * (const (p := p) l).measureIntegralDef_2 m) / ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hae : ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p := h
  have aux_sym_2670 : ∀ ε : ℝ≥0, Integrable (fun μ => 2 * auxDef_1133 p (l + ε * γ.1 μ : ℝ≥0) μ ^ 2) m :=
    fun ε => integrable_lem_76 h ((const l).add (γ.smul ε))
  have h_step_46634 : ∀ ε : ℝ≥0, Integrable (fun μ => 2 * auxDef_1133 p (l - ε * γ.1 μ : ℝ≥0) μ ^ 2) m :=
    fun ε => integrable_lem_76 h ((const l).aux_decl_180 (γ.smul ε))
  have int : ∀ ε : ℝ≥0, Integrable (fun μ => 2 * auxDef_1133 p (l + ε * γ.1 μ : ℝ≥0) μ ^ 2 +
      2 * auxDef_1133 p (l - ε * γ.1 μ : ℝ≥0) μ ^ 2) m := fun ε => (aux_sym_2670 ε).add (h_step_46634 ε)
  have aux_sym_5521 : Integrable (fun μ => 2 * (2 * auxDef_1133 p l μ ^ 2)) m := (integrable_lem_76 h (const l)).const_mul 2
  have e : ∀ ε : ℝ≥0, (((const l).add (γ.smul ε)).measureIntegralDef_2 m + ((const l).aux_decl_180 (γ.smul ε)).measureIntegralDef_2 m -
      2 * (const (p := p) l).measureIntegralDef_2 m) / ε = ∫ μ, nnrealDef_92 p l (γ.1 μ) ε μ ∂m := fun ε => by
    simp only [nnrealDef_92]
    rw [integral_div, integral_sub (int ε) aux_sym_5521, integral_add (aux_sym_2670 ε) (h_step_46634 ε), integral_const_mul 2 fun μ =>
      2 * auxDef_1133 p l μ ^ 2, integral_eq_lem_25, integral_eq_lem_25, integral_eq_lem_25]
    rfl
  simp only [e]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun ε μ => nnrealDef_92 p l (γ.1 μ) ε μ) (f := fun _ => 0) (fun _ => 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)))
    (.of_forall fun ε => (((int ε).sub aux_sym_5521).div_const (ε : ℝ)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · simpa only [integral_zero] using lim
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact hae.mono fun μ hμ => le_of_nnreal_lem_126 l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2 (one_pos.trans_le hμ.1)
  · filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ aux_sym_8036
    exact tendsto_nhds_of_nnreal_lem_8 hl.1 _ (one_pos.trans_le hμ.1) aux_sym_8036

end aux_sym_4249.aux_sym_1256.AuxNs3727
