module

public import Proofs.Measure.MeasurableMeasureIntegrableLt8

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3727
open aux_sym_4209
variable {p : ℕ} [Fact p.Prime]

theorem i_union_eq_lem_10 {l : ℝ} (hl : 0 < l) :
    {μ | auxDef_10748 p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := by
  intro μ (hμ : auxDef_10748 p l μ = l)
  rw [aux_eq_lem_6923 hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rwa [mem_singleton_iff, zpow_neg,
    eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ (one_pos.trans aux_lt_lem_633).ne')]

theorem nnreal_of_measure_lem (m : Measure ℝ) [IsFiniteMeasure m] :
    {l : ℝ≥0 | ¬measureNnrealDef p m l}.Countable := by
  have hS := Measure.countable_meas_level_set_pos (μ := m) measurable_id
  refine ((countable_singleton 0).union (countable_iUnion fun n : ℤ =>
    hS.preimage (f := fun l : ℝ≥0 => (l : ℝ) * (p : ℝ) ^ n) fun a b h =>
      NNReal.coe_injective (mul_right_cancel₀ (zpow_ne_zero _ (one_pos.trans aux_lt_lem_633).ne') h)))
    |>.mono fun l hl => ?_
  rcases eq_or_ne l 0 with rfl | h0
  · exact .inl rfl
  refine .inr (mem_iUnion.2 (not_forall_not.1 fun hn => hl ⟨pos_iff_ne_zero.2 h0,
    measure_mono_null (i_union_eq_lem_10 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)))
      (measure_iUnion_null fun n => by simpa using hn n)⟩))

def nnrealDef_92 (p : ℕ) (l g ε : ℝ≥0) (μ : ℝ) : ℝ :=
  (2 * auxDef_1133 p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * auxDef_1133 p (l - ε * g : ℝ≥0) μ ^ 2 -
    2 * (2 * auxDef_1133 p l μ ^ 2)) / ε

theorem tendsto_nhds_of_nnreal_lem_8 {l : ℝ≥0} (hl : 0 < l) (g : ℝ≥0) {μ : ℝ} (hμ : 0 < μ)
    (h : auxDef_10748 p l μ ≠ l) :
    Tendsto (fun ε => nnrealDef_92 p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have aux_sym_3679 : ∀ f : ℝ≥0 → ℝ≥0, Continuous f → f 0 = l →
      ∀ᶠ ε in 𝓝[>] 0, auxDef_10748 p (f ε) μ = auxDef_10748 p l μ := fun f hf h0 => by
    have := (NNReal.continuous_coe.comp hf).tendsto 0
    rw [Function.comp_apply, h0] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually
      (eventually_nhds_eq_lem_12 (NNReal.coe_pos.2 hl) hμ h)
  have hs : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε * g < l := nhdsWithin_le_nhds <|
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hl)
  have hq : Tendsto (fun ε : ℝ≥0 => ((p : ℝ) + 1) ^ 2 * g ^ 2 * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul NNReal.continuous_coe).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine hq.congr' ?_
  have aux_sym_10764 : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, auxDef_10748 p (l + ε * g : ℝ≥0) μ = auxDef_10748 p l μ :=
    aux_sym_3679 _ (by fun_prop) (by simp)
  have hdn : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, auxDef_10748 p (l - ε * g : ℝ≥0) μ = auxDef_10748 p l μ :=
    aux_sym_3679 _ (by fun_prop) (by simp)
  filter_upwards [aux_sym_10764, hdn, hs, self_mem_nhdsWithin] with ε aux_sym_10764 hdn hs hε
  simp only [nnrealDef_92, aux_eq_lem_15618]
  rw [aux_sym_10764, hdn, NNReal.coe_sub hs.le, NNReal.coe_add, NNReal.coe_mul]
  field_simp [(NNReal.coe_pos.2 (show 0 < ε from hε)).ne']
  ring

theorem le_of_nnreal_lem_126 (l : ℝ≥0) {g C ε : ℝ≥0} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) :
    |nnrealDef_92 p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hg' : (ε : ℝ) * g ≤ ε * C :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hg) ε.coe_nonneg
  have hC : (ε : ℝ) * g ≤ C := by
    simpa using NNReal.coe_le_coe.2 (mul_le_mul hε₁ hg zero_le zero_le_one)
  have key : ∀ t : ℝ≥0, (t : ℝ) + l ≤ 2 * l + C → |(t : ℝ) - l| ≤ ε * C →
      |auxDef_1133 p t μ ^ 2 - auxDef_1133 p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * C) * ε :=
    fun t h₁ h₂ => (aux_le_lem_5588 l.coe_nonneg t.coe_nonneg hμ).trans <| by
      calc _ ≤ ((p + 1) / 2 : ℝ) ^ 2 * ((2 * l + C) * (ε * C)) := by gcongr
        _ = _ := by ring
  have aux_sym_10764 := key (l + ε * g) (by push_cast; linarith)
    (by rw [NNReal.coe_add, NNReal.coe_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact hg')
  have hv₁ := NNReal.coe_le_coe.2 (tsub_le_self (a := l) (b := ε * g))
  have hv₂ := NNReal.coe_le_coe.2 (le_tsub_add (b := l) (a := ε * g))
  push_cast at hv₂
  have hdn := key (l - ε * g) (by linarith [C.coe_nonneg])
    (abs_le.2 ⟨by linarith, by linarith [hε'.le]⟩)
  rw [nnrealDef_92, abs_div, abs_of_pos hε', div_le_iff₀ hε']
  rw [abs_le] at aux_sym_10764 hdn ⊢
  constructor <;> linarith [aux_sym_10764.1, aux_sym_10764.2, hdn.1, hdn.2]

theorem tendsto_nhds_of_measure_lem_2 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : measureNnrealDef p m l) (γ : aux_sym_4209 (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((const l).add (γ.smul ε)).measureIntegralDef_2 m +
      ((const l).aux_decl_180 (γ.smul ε)).measureIntegralDef_2 m - 2 * (const (p := p) l).measureIntegralDef_2 m) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hint (ε : ℝ≥0) : Integrable (fun μ => nnrealDef_92 p l (γ.1 μ) ε μ) m :=
    (((integrable_lem_76 h ((const l).add (γ.smul ε))).add
      (integrable_lem_76 h ((const l).aux_decl_180 (γ.smul ε)))).sub
        ((integrable_lem_76 h (const l)).const_mul 2)).div_const _
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := m)
    (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun ε μ => nnrealDef_92 p l (γ.1 μ) ε μ) (f := fun _ => 0)
    (fun _ => 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)))
    (.of_forall fun ε => (hint ε).aestronglyMeasurable)
    ((Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).mono fun ε hε =>
      (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ =>
        le_of_nnreal_lem_126 l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2.le (one_pos.trans_le hμ.1))
    (integrable_const _) (by
      filter_upwards [ae_iff.2 (by simpa using hl.2 : m {μ | ¬auxDef_10748 p l μ ≠ l} = 0),
        (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h)] with μ hk hμ
      exact tendsto_nhds_of_nnreal_lem_8 hl.1 _ (one_pos.trans_le hμ.1) hk)
  rw [integral_zero] at hlim
  refine hlim.congr fun ε => ?_
  have h_step_10188 := integrable_lem_76 h ((const l).add (γ.smul ε))
  have aux_sym_5416 := integrable_lem_76 h ((const l).aux_decl_180 (γ.smul ε))
  have i₀ := integrable_lem_76 h (const (p := p) l)
  simp only [nnrealDef_92]
  rw [integral_div, integral_sub, integral_add]
  all_goals first | exact h_step_10188 | exact aux_sym_5416 | exact i₀.const_mul 2 | exact h_step_10188.add aux_sym_5416 |
    (simp only [integral_eq_lem_25, integral_const_mul]; rfl)

end aux_sym_4249.aux_sym_1256.AuxNs3727
