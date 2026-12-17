module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasureZmodPrime181
public import Proofs.Measure.MeasurableMeasureIntegral123
public import Proofs.Measure.MeasureIntegralZmodEq8
public import Proofs.Measure.MeasurableMeasurePrimeEq6
public import Proofs.Measure.MeasurableMeasureIntegrable158

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs5447
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
  {n : ℕ} {T aux_sym_1872 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open aux_sym_9833.Cone in
theorem nnreal_card_lem_2 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [zmodNnrealFinsetDef_13, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

omit [Fact p.Prime] in
open aux_sym_9833.Cone in
theorem card_indicator_le_of_nnreal_lem (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ ≤
        (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) * min hi μ := by
  rw [nnreal_card_lem_2]
  have hsub : ((a m μ - c m μ : ℝ≥0) : ℝ) = (a m μ : ℝ) - c m μ := NNReal.coe_sub hca
  rw [hsub]
  have aux_sym_6142 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Set.Icc lo hi
      · rw [Set.indicator_of_mem hm]
        have : 0 ≤ hi := le_trans hμ.le hm.2
        positivity
      · rw [Set.indicator_of_notMem hm]
    have aux_sym_2099 : min (0 : ℝ) μ = 0 := min_eq_left hμ.le
    rw [aux_sym_2099]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have aux_sym_2099 : min ((a m μ : ℝ) - c m μ) μ = (a m μ : ℝ) - c m μ := min_eq_left h3
    rw [aux_sym_2099]
    have aux_sym_5302 : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ aux_sym_6142] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith

open aux_sym_9833.Cone aux_sym_4249.AuxNs4096 MeasureTheory in
theorem integral_card_le_of_nnreal_lem (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * (∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min hi.toNNReal μ.toNNReal) := by
  have h_step_41930 : aux_decl_165 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have h_step_5248 : 0 < hi := lt_of_lt_of_le hlo hlh
  obtain ⟨B, hB⟩ := ha.2.1
  set k : ℝ := (N.card : ℝ) with h_step_4589
  have aux_sym_6142 : 0 ≤ k := by positivity
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with h_step_14440
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have aux_sym_6653 : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have h_step_33835 : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [h_step_14440]; linarith
  set f : ℝ → ℝ := fun μ => (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (aux_sym_9833.aux_sym_23 p (fun μ => min hi.toNNReal μ.toNNReal) μ : ℝ) with h_step_21895
  set g1 : ℝ → ℝ := (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ * μ) with h_step_23333
  set g2 : ℝ → ℝ := (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * hi * μ) with h_step_46209
  have h_step_33196 : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min hi.toNNReal μ.toNNReal) =
      ∫ μ, f μ ∂measureEnnrealDef p := by
    simp only [integralPrimeNnrealDef, h_step_21895]
  have aux_sym_3898 : ∀ μ, 0 < μ → (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ _ => by
    rw [nnreal_card_lem_2, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ aux_decl_165 p := h_step_41930 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [h_step_21895, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ h_step_5248.le, Real.coe_toNNReal _ hμ0.le]
      rw [aux_sym_3898 μ hμ0]
    · have hμ' : μ ∉ aux_decl_165 p := h_step_41930 ▸ hμ
      simp only [h_step_21895, aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have h_step_9040 : ∀ μ, 0 < μ → max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * d μ := by
    intro μ hμ0
    have := (card_indicator_le_of_nnreal_lem N a c m hμ0 (hca μ) hk (hd μ)).1
    rw [aux_sym_3898 μ hμ0] at this; exact this
  have hfg : ∀ μ, g1 μ - g2 μ ≤ f μ := by
    intro μ
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have h2 := (card_indicator_le_of_nnreal_lem N a c m hμ0 (hca μ) hk (hd μ)).2
      rw [aux_sym_3898 μ hμ0] at h2
      have hg2 : g2 μ = (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
        simp only [h_step_46209]
        by_cases hI : μ ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from ⟨hI, hμ⟩)]
        · rw [Set.indicator_of_notMem hI,
            Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hI h.1)]
      rw [hg2, Set.indicator_of_mem hμ]
      simp only [h_step_23333, Set.indicator_of_mem hμ]
      exact h2
    · simp only [h_step_23333, h_step_46209, Set.indicator_of_notMem hμ,
        Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hμ h.2)]
      simp
  have h_step_27294 : Integrable g1 (measureEnnrealDef p) := by
    refine Integrable.of_bound (((measurable_const.mul hdm).mul measurable_id).indicator
      measurableSet_Ioo).aestronglyMeasurable (k * B * p) (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_step_23333]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by
        have := aux_sym_6653 μ; have : (0 : ℝ) ≤ μ := le_of_lt (lt_trans zero_lt_one hμ.1); positivity)]
      have hB0 : (0 : ℝ) ≤ B := B.2
      have := h_step_33835 μ
      have h1 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left this aux_sym_6142
      have h2 : 0 ≤ k * d μ := mul_nonneg aux_sym_6142 (aux_sym_6653 μ)
      nlinarith [hμ.1, hμ.2]
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have hB0 : (0 : ℝ) ≤ B := B.2
      positivity
  have h_step_27989 : Integrable g2 (measureEnnrealDef p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * hi * hi)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_step_46209]
    by_cases hμ : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hfi : Integrable f (measureEnnrealDef p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ (measurable_const.min measurable_id)
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * hi) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min hi μ := le_min h_step_5248.le hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 := h_step_9040 μ hμ0
      have h2 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left (h_step_33835 μ) aux_sym_6142
      have h3 : min hi μ ≤ hi := min_le_left _ _
      calc max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ ≤ (k * B) * hi :=
            mul_le_mul (h1.trans h2) h3 hm0 (by have : (0 : ℝ) ≤ B := B.2; positivity)
        _ = k * B * hi := rfl
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have : (0 : ℝ) ≤ B := B.2
      positivity
  have h_step_52910 : ∀ μ, g1 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
    by_contra hc'
    exact h (by simp only [h_step_23333]; exact Set.indicator_of_notMem (show μ ∉ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm) _)
  have h1 : ∫ μ, g1 μ ∂measureEnnrealDef p = k * ∫ μ in aux_decl_165 p, d μ := by
    rw [integral_eq_of_prime_lem h_step_52910]
    have : ∫ μ in Set.Ioi (0 : ℝ), g1 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_step_23333]
      by_cases hm : μ ∈ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (show Set.Ioo 1 (p : ℝ) ⊆ Set.Ioi 0 from fun x hx => lt_trans zero_lt_one hx.1), h_step_41930,
      integral_const_mul]
  have h2 : ∫ μ, g2 μ ∂measureEnnrealDef p ≤ 2 * hi ^ 2 := by
    have h_step_8927 : ∀ μ, g2 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
      by_contra hc'
      exact h (by
        simp only [h_step_46209]
        exact Set.indicator_of_notMem (show μ ∉ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_eq_of_prime_lem h_step_8927]
    have : ∫ μ in Set.Ioi (0 : ℝ), g2 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * hi) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_step_46209]
      by_cases hm : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc lo hi := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) ≤ hi - lo := by
      calc _ ≤ volume.real (Set.Icc lo hi) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = hi - lo := Real.volume_real_Icc_of_le hlh
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  calc k * (∫ μ in aux_decl_165 p, d μ) - 2 * hi ^ 2 ≤ ∫ μ, g1 μ ∂measureEnnrealDef p - ∫ μ, g2 μ ∂measureEnnrealDef p := by
        rw [h1]; exact sub_le_sub_left h2 _
    _ = ∫ μ, (g1 μ - g2 μ) ∂measureEnnrealDef p := (integral_sub h_step_27294 h_step_27989).symm
    _ ≤ ∫ μ, f μ ∂measureEnnrealDef p := integral_mono (h_step_27294.sub h_step_27989) hfi fun μ => hfg μ
    _ = _ := h_step_33196.symm

open aux_sym_9833.Cone aux_sym_4249.AuxNs4096 MeasureTheory in
theorem log_card_le_of_nnreal_lem_2 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi aux_sym_1872 : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (aux_sym_6184 : ∀ μ, (a m μ : ℝ) ≤ aux_sym_1872) :
    integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m)) ≤ N.card * aux_sym_1872 * Real.log p := by
  have h_step_41930 : aux_decl_165 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have h_step_19939 : 0 ≤ aux_sym_1872 := le_trans (a m 0).2 (aux_sym_6184 0)
  have aux_sym_2202 : ∀ μ, (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m) μ : ℝ) ≤ N.card * aux_sym_1872 := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ aux_decl_165 p := h_step_41930 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ']
      have h1 := (card_indicator_le_of_nnreal_lem N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ aux_sym_1872 := by
        have := aux_sym_6184 μ; have : (0 : ℝ) ≤ c m μ := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * aux_sym_1872 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' : μ ∉ aux_decl_165 p := h_step_41930 ▸ hμ
      rw [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ', NNReal.coe_zero]
      positivity
  calc integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m))
      ≤ ∫ _, (N.card * aux_sym_1872 : ℝ) ∂measureEnnrealDef p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall aux_sym_2202)
    _ = N.card * aux_sym_1872 * Real.log p := by
        rw [integral_const, smul_eq_mul, aux_sym_9833.AuxNs257.log_eq_lem_102]; ring

open aux_sym_9833.Cone aux_sym_4249.AuxNs4096 MeasureTheory in
theorem card_le_of_nnreal_lem_14 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * aux_sym_127 p n c ≤ aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => a) fun _ => c) := by
  obtain ⟨-, hC⟩ := card_eq_zero_of_nnreal_lem (N := N) hW ha hc hac hk hd
  have h_step_37186 : AuxNs5949 n (zmodNnrealFinsetDef_26 N (fun _ => a) fun _ => c) :=
    aux_lem_5679 hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  simp only [Cone.aux_sym_127, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [integralPrimeNnrealDef_3]
  rw [← integral_const_mul]
  refine integral_mono ((aux_lem_23691 (aux_lem_1847 hc i).1).const_mul _) (aux_lem_23691 (aux_lem_1847 h_step_37186 i).1) fun μ => ?_
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ aux_sym_6004 N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

open Classical aux_sym_9833.Cone aux_sym_4249.AuxNs4096 in
theorem finset_card_le_of_log_lem_2 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) :
    2 * N.card * (hi * primeNnrealSumDef p n (fun b' : σ₁ => b (some (.inr b'))) + nnrealFinsetSumDef_4 p n (b none) (b (some (.inr j)))) -
        100 * aux_sym_1872 ^ 2 * T ^ 2 ≤
      2 * (hi.toNNReal * aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => b none) fun _ => b (some (.inr j))) +
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => b none) - fun _ => b (some (.inr j))) m))
            (aux_sym_9833.aux_sym_23 p fun μ => min hi.toNNReal μ.toNNReal) +
          N.card * hi.toNNReal * ∑ b' ∈ Finset.univ.filter (· ≠ j), aux_sym_127 p n (b (some (.inr b'))) -
          3 * hi.toNNReal * zmodPrimeNnrealDef_3 p n N (fun _ => b none) (fun _ => b (some (.inr j))) / (N.card - 2)) := by
  set a := b none with h_step_39045
  set c := b (some (.inr j)) with h_step_47321
  have ha := hb none
  have hc := hb (some (.inr j))
  have h_step_5248 : 0 < hi := lt_of_lt_of_le hlo hlh
  have h_step_19939 : 0 ≤ aux_sym_1872 := le_trans h_step_5248.le hhi
  have ht : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_step_5248.le
  rw [ht]
  have aux_sym_9068 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with h_step_4589
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := aux_sym_3898
  have hC : k * aux_sym_127 p n c ≤ aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => a) fun _ => c) := by
    refine card_le_of_nnreal_lem_14 N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (aux_sym_3898 m μ h0).2
  have hP : k * nnrealFinsetSumDef_4 p n a c - 2 * n * hi ^ 2 ≤
      ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m))
        (aux_sym_9833.aux_sym_23 p fun μ => min hi.toNNReal μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n, k * (∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min hi.toNNReal μ.toNNReal) :=
      fun m _ => integral_card_le_of_nnreal_lem N hW ha hc m (hca m) hk hlo hlh (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    simp only [nnrealFinsetSumDef_4]
    linarith
  have h_step_45122 : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_29166 : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : zmodPrimeNnrealDef_3 p n N (fun _ => a) (fun _ => c) ≤ k * aux_sym_1872 * T := by
    have h1 : ∀ m ∈ Finset.range n, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m)) ≤
        k * aux_sym_1872 * Real.log p :=
      fun m _ => log_card_le_of_nnreal_lem_2 N hW m (hca m) hk (hd m) (fun μ => aux_sym_6184 none m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * aux_sym_1872 * Real.log p) ≤ k * aux_sym_1872 * T := by
      have : 0 ≤ k * aux_sym_1872 := by positivity
      nlinarith
    simp only [zmodPrimeNnrealDef_3]
    linarith
  have hG' : 3 * hi * zmodPrimeNnrealDef_3 p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * aux_sym_1872 ^ 2 * T := by
    have aux_sym_969 : 0 < k - 2 := by linarith
    rw [div_le_iff₀ aux_sym_969]
    have h1 : 3 * hi * zmodPrimeNnrealDef_3 p n N (fun _ => a) (fun _ => c) ≤ 3 * hi * (k * aux_sym_1872 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : hi * aux_sym_1872 ≤ aux_sym_1872 ^ 2 := by nlinarith
    have aux_sym_4786 : 0 ≤ T := by linarith
    have h3 : 3 * hi * (k * aux_sym_1872 * T) ≤ 9 * aux_sym_1872 ^ 2 * T * (k - 2) := by
      have : 3 * hi * (k * aux_sym_1872 * T) = 3 * k * T * (hi * aux_sym_1872) := by ring
      rw [this]
      have h4 : 3 * k * T * (hi * aux_sym_1872) ≤ 3 * k * T * aux_sym_1872 ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * aux_sym_1872 ^ 2 ≤ 9 * aux_sym_1872 ^ 2 * T * (k - 2) := by
        have : 0 ≤ aux_sym_1872 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hsplit : primeNnrealSumDef p n (fun b' : σ₁ => b (some (.inr b'))) =
      aux_sym_127 p n c + ∑ b' ∈ Finset.univ.filter (· ≠ j), aux_sym_127 p n (b (some (.inr b'))) := by
    rw [Finset.filter_ne', primeNnrealSumDef, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have h_step_19785 : 4 * n * hi ^ 2 + 18 * aux_sym_1872 ^ 2 * T ≤ 100 * aux_sym_1872 ^ 2 * T ^ 2 := by
    have h1 : hi ^ 2 ≤ aux_sym_1872 ^ 2 := by nlinarith
    have h2 : (n : ℝ) * hi ^ 2 ≤ 2 * T * aux_sym_1872 ^ 2 := by nlinarith
    have h3 : T ≤ T ^ 2 := by nlinarith
    have h4 : aux_sym_1872 ^ 2 * T ≤ aux_sym_1872 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have aux_sym_10051 : hi * (k * aux_sym_127 p n c) ≤ hi * aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC h_step_5248.le
  nlinarith

end aux_sym_9833.AuxNs5447
