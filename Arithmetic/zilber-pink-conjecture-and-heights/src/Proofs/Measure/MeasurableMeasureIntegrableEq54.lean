module
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Measure.MeasurableMeasureIntegrable67
public import Proofs.Measure.MeasurableMeasureIntegrableLe50
public import Proofs.Measure.MeasurableMeasureIntegrable149

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833
open aux_sym_4249 MeasureTheory

private theorem aux_eq_lem_7828 {g : aux_sym_6503} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) :
    i = j := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, g.β * Real.exp (a * g.η) < μ → μ ≤ g.β * Real.exp ((b + 1) * g.η) → a < b + 1 := by
    intro a b h1 h2
    have h3 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) :=
      lt_of_mul_lt_mul_left (h1.trans_le h2) g.fld_2271.le
    rw [Real.exp_lt_exp] at h3
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.fld_2681.le
    exact_mod_cast h4
  have := key i j hi.1 hj.2
  have := key j i hj.1 hi.2
  omega

private theorem aux_lt_lem_665 {g : aux_sym_6503} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) : g.β < μ := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ
  calc g.β ≤ g.β * Real.exp (i * g.η) :=
        le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le))
    _ < μ := hμ.1

private theorem exp_subset_lem {g : aux_sym_6503} {i : ℕ} (hi : i < g.K) :
    g.aux_sym_2084 i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  intro μ hμ
  refine ⟨aux_lt_lem_665 hμ, ?_⟩
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ
  have h_step_47289 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
  exact hμ.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_47289 g.fld_2681.le)) g.fld_2271.le)

private theorem aux_lem_30667 (g : aux_sym_6503) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.aux_sym_2084 i := by
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  set x := Real.log (μ / g.β) / g.η with hx
  have h_step_30977 : μ = g.β * Real.exp (x * g.η) := by
    rw [hx, div_mul_cancel₀ _ hη.ne', Real.exp_log (div_pos hμ hβ)]
    field_simp
  have hax : (a : ℝ) < x := by
    rw [h_step_30977] at h1
    have := lt_of_mul_lt_mul_left h1 hβ.le
    rw [Real.exp_lt_exp] at this
    exact lt_of_mul_lt_mul_right this hη.le
  have hxb : x ≤ b := by
    rw [h_step_30977] at h2
    have := le_of_mul_le_mul_left h2 hβ
    rw [Real.exp_le_exp] at this
    exact le_of_mul_le_mul_right this hη
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hax.le
  have hc1 : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hax
  have hcb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hxb
  have hcx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxc : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  refine ⟨⌈x⌉₊ - 1, by omega, by omega, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc, hcast]
  rw [h_step_30977]
  constructor
  · apply mul_lt_mul_of_pos_left _ hβ
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith) hη
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le

private theorem exp_mem_lem_13 {g : aux_sym_6503} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) :
    Real.exp (L * g.η) * μ ∈ g.aux_sym_2084 (i + L) := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ ⊢
  have he : 0 < Real.exp (L * g.η) := Real.exp_pos _
  push_cast
  constructor
  · calc g.β * Real.exp ((i + L) * g.η) = Real.exp (L * g.η) * (g.β * Real.exp (i * g.η)) := by
          rw [add_mul, Real.exp_add]; ring
      _ < Real.exp (L * g.η) * μ := mul_lt_mul_of_pos_left hμ.1 he
  · calc Real.exp (L * g.η) * μ ≤ Real.exp (L * g.η) * (g.β * Real.exp ((i + 1) * g.η)) :=
          mul_le_mul_of_nonneg_left hμ.2 he.le
      _ = g.β * Real.exp ((i + L + 1) * g.η) := by
          rw [show ((i : ℝ) + L + 1) * g.η = L * g.η + (i + 1) * g.η by ring, Real.exp_add]; ring

private theorem finset_indicator_eq_lem_4 (g : aux_sym_6503) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) :
    ∑ j ∈ Finset.range g.K, c j * (g.aux_sym_2084 j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ g.aux_sym_2084 j := fun h => hj (aux_eq_lem_7828 h hμ)
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

private theorem finset_indicator_eq_zero_lem (g : aux_sym_6503) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    ∑ j ∈ Finset.range g.K, c j * (g.aux_sym_2084 j).indicator 1 μ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

private theorem AuxNs38.aux_eq_lem_12064 {g : aux_sym_6503} (S : AuxNs38 g) {i : ℕ} (hi : i < g.K) {μ : ℝ}
    (hμ : μ ∈ g.aux_sym_2084 i) : S.auxDef_6692 μ = S.f i := by
  unfold AuxNs38.auxDef_6692
  exact finset_indicator_eq_lem_4 g (fun j => (S.f j : ℝ)) hi hμ

private theorem AuxNs38.aux_eq_zero_lem_1643 {g : aux_sym_6503} (S : AuxNs38 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    S.auxDef_6692 μ = 0 := by
  unfold AuxNs38.auxDef_6692
  exact finset_indicator_eq_zero_lem g (fun j => (S.f j : ℝ)) hμ

private theorem AuxNs38.aux_eq_zero_lem_1486 {g : aux_sym_6503} (S : AuxNs38 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    S.finsetIndicatorSumDef_5 μ = 0 := by
  unfold AuxNs38.finsetIndicatorSumDef_5
  exact finset_indicator_eq_zero_lem g (fun j => (S.φ j : ℝ)) hμ

private theorem AuxNs38.aux_le_lem_8054 {g : aux_sym_6503} (S : AuxNs38 g) (μ : ℝ) : 0 ≤ S.auxDef_6692 μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem AuxNs38.aux_le_lem_1497 {g : aux_sym_6503} (S : AuxNs38 g) (μ : ℝ) : 0 ≤ S.finsetIndicatorSumDef_5 μ ∧ S.finsetIndicatorSumDef_5 μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.aux_eq_lem_14186 hi hμ]
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast S.fld_1363 i⟩
  · push Not at h
    rw [S.aux_eq_zero_lem_1486 h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem AuxNs38.measurable_lem_60 {g : aux_sym_6503} (S : AuxNs38 g) : Measurable S.auxDef_6692 := by
  unfold AuxNs38.auxDef_6692
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem AuxNs38.measurable_lem_74 {g : aux_sym_6503} (S : AuxNs38 g) : Measurable S.finsetIndicatorSumDef_5 := by
  unfold AuxNs38.finsetIndicatorSumDef_5
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem AuxNs38.aux_eq_lem_6727 {g : aux_sym_6503} (S : AuxNs38 g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s = min (S.auxDef_6692 μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.aux_eq_lem_14186 hi hμ, hφ i]
    simp
  · push Not at h
    rw [S.aux_eq_zero_lem_1486 h, S.aux_eq_zero_lem_1643 h]
    simp [min_eq_left hs]

private theorem AuxNs38.integrable_lem_33 {g : aux_sym_6503} (S : AuxNs38 g) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun μ => S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ) (Set.Ioi c) := by
  have hmeas : Measurable (fun μ => S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ) :=
    (S.measurable_lem_74.mul ((S.measurable_lem_60.mul measurable_id).min measurable_const)).div measurable_id
  have hind : (fun μ => S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator
        (fun μ => S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ) := by
    funext μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      have : ∀ i < g.K, μ ∉ g.aux_sym_2084 i := fun i hi h => hμ (exp_subset_lem hi h)
      rw [S.aux_eq_zero_lem_1486 this, zero_mul, zero_div]
  have hon : IntegrableOn (fun μ => S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ)
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
    refine Measure.integrableOn_of_bounded (M := s / g.β) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hμ0 : 0 < μ := g.fld_2271.trans hμ.1
    obtain ⟨h0, h1⟩ := S.aux_le_lem_1497 μ
    have hm0 : 0 ≤ min (S.auxDef_6692 μ * μ) s := le_min (mul_nonneg (S.aux_le_lem_8054 μ) hμ0.le) hs
    have hm1 : min (S.auxDef_6692 μ * μ) s ≤ s := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg h0 hm0) hμ0.le)]
    calc S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ ≤ s / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          nlinarith
      _ ≤ s / g.β := div_le_div_of_nonneg_left hs g.fld_2271 hμ.1.le
  rw [hind]
  exact (hon.integrable_indicator measurableSet_Ioc).integrableOn

private theorem AuxNs38.aux_le_lem_415 {g : aux_sym_6503} (S : AuxNs38 g) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    0 ≤ S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ :=
  div_nonneg (mul_nonneg (S.aux_le_lem_1497 μ).1 (le_min (mul_nonneg (S.aux_le_lem_8054 μ) hμ.le) hs)) hμ.le

private theorem AuxStruct14.aux_eq_lem_12448 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 j) :
    t.finsetIndicatorSumDef μ = t.aux_sym_8806 j := by
  unfold AuxStruct14.finsetIndicatorSumDef
  split_ifs with hle
  · exact absurd hle (not_le.mpr (aux_lt_lem_665 hμ))
  by_cases hj : j < g.K
  · exact finset_indicator_eq_lem_4 g (fun i => (t.aux_sym_8806 i : ℝ)) hj hμ
  · rw [finset_indicator_eq_zero_lem g _ (fun i hi h => hj (by rwa [aux_eq_lem_7828 h hμ] at hi)),
      t.zero j (not_lt.mp hj)]
    simp

theorem integral_exp_le_lem_7 {g : aux_sym_6503} {L : ℕ} (aux_sym_8806 : AuxStruct14 g L) {iA aux_sym_6470 : ℕ} (hK : g.K ≤ 2 * L) (hL : L ≤ iA)
    (h_step_2835 : iA ≤ aux_sym_6470) (htA : aux_sym_6470 ≤ g.K) (h1 : ∀ i, iA ≤ i → i < aux_sym_6470 → aux_sym_8806.aux_sym_8806 i = 1) (h0 : ∀ i, aux_sym_6470 ≤ i → aux_sym_8806.aux_sym_8806 i = 0)
    {r m c M j₀ vr a top : ℝ} {F : ℝ → ℝ} (hD : MeasurableStruct r aux_sym_8806.n F aux_sym_8806.finsetIndicatorSumDef m c M j₀ vr a top)
    (h_step_714 : vr = Real.exp (L * g.η)) (aux_sym_1391 : j₀ = g.β * vr) (hH : r * a = g.β * Real.exp (aux_sym_6470 * g.η))
    {P : ℕ} (hP : 2 ≤ P) (h_step_43303 : 4 * (r * a) / P ≤ g.β * Real.exp (iA * g.η)) {s ϑ : ℝ} (aux_sym_4395 : 0 ≤ ϑ)
    (hs : s = depth F aux_sym_8806.finsetIndicatorSumDef j₀ vr (r * a / P) ∨ (s = 0 ∧ depth F aux_sym_8806.finsetIndicatorSumDef j₀ vr (r * a / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (r * a / P), depth F aux_sym_8806.finsetIndicatorSumDef j₀ vr μ / μ) -
        4 * aux_sym_8806.n * (g.β * Real.exp (iA * g.η)) / P - ϑ * Real.log (r * a / g.β) -
        4 * g.η * s * (g.K * g.η) ≤
      (g.aux_sym_4361 iA aux_sym_6470).aux_sym_5421 (r * a) s P + (aux_sym_8806.auxDef_13255 iA).aux_sym_5421 (g.β * Real.exp (iA * g.η)) s P -
        s * Real.log P := by
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h_step_41758 : 0 < r * a := by rw [hH]; positivity
  have hs0 : 0 ≤ s := by
    rcases hs with hs | ⟨hs, _⟩
    · rw [hs]; exact (aux_le_lem_7430 hD (div_pos h_step_41758 hP0)).1
    · rw [hs]
  have aux_sym_4200 : ∀ x y : ℕ, x ≤ y → g.β * Real.exp (x * g.η) ≤ g.β * Real.exp (y * g.η) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hη.le))
      hβ.le
  have h_step_29554 : ∀ i < g.K, ∀ μ ∈ g.aux_sym_2084 i,
      (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ = if i < iA then (aux_sym_8806.aux_sym_8131 i : ℝ) else 0 := by
    intro i hi μ hμ
    rw [AuxNs38.aux_eq_lem_12064 _ hi hμ]
    by_cases h' : i < iA <;> simp [AuxStruct14.auxDef_13255, h']
  have h_step_48527 : ∀ i < g.K, ∀ μ ∈ g.aux_sym_2084 i,
      (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ = if iA ≤ i ∧ i < aux_sym_6470 then (1 : ℝ) else 0 := by
    intro i hi μ hμ
    rw [AuxNs38.aux_eq_lem_12064 _ hi hμ]
    by_cases h' : iA ≤ i ∧ i < aux_sym_6470 <;> simp [aux_sym_6503.aux_sym_4361, h']
  have hn1 : iA < aux_sym_6470 → (1 : ℝ) ≤ aux_sym_8806.n := by
    intro hlt
    have e2 : aux_sym_8806.aux_sym_8806 iA ≤ aux_sym_8806.aux_sym_8806 0 := aux_sym_8806.anti (Nat.zero_le iA)
    rw [h1 iA le_rfl hlt] at e2
    show (1 : ℝ) ≤ (aux_sym_8806.aux_sym_8806 0 : ℝ)
    exact_mod_cast e2
  have aux_sym_4786 : ∀ μ, μ ≤ g.β * Real.exp (iA * g.η) → (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ = 0 := by
    intro μ hμ
    by_cases h' : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := h'
      rw [h_step_48527 i hi μ h_step_27829, if_neg]
      rintro ⟨hi1, -⟩
      have hlo : g.β * Real.exp (i * g.η) < μ := by
        simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h_step_27829
        exact h_step_27829.1
      linarith [aux_sym_4200 iA i hi1]
    · push Not at h'
      exact AuxNs38.aux_eq_zero_lem_1643 _ h'
  have aux_sym_9572 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ = 1 ∧
      (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ = 0 := by
    rintro μ ⟨hlo, hhi⟩
    obtain ⟨i, hi1, aux_sym_3241, h_step_27829⟩ := aux_lem_30667 g hlo (hhi.trans_eq hH)
    have h_step_47289 : i < g.K := by omega
    rw [h_step_48527 i h_step_47289 μ h_step_27829, h_step_29554 i h_step_47289 μ h_step_27829]
    simp [not_lt.mpr hi1, hi1, aux_sym_3241]
  have aux_sym_706 : ∀ μ, 0 ≤ (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ := fun μ =>
    add_nonneg (AuxNs38.aux_le_lem_8054 _ μ) (AuxNs38.aux_le_lem_8054 _ μ)
  have aux_sym_875 : ∀ μ, (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ ≤ aux_sym_8806.n := by
    intro μ
    by_cases h' : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := h'
      rw [h_step_29554 i hi μ h_step_27829, h_step_48527 i hi μ h_step_27829]
      have h_step_35699 : (aux_sym_8806.aux_sym_8131 i : ℝ) ≤ aux_sym_8806.n := by
        show (aux_sym_8806.aux_sym_8131 i : ℝ) ≤ (aux_sym_8806.aux_sym_8806 0 : ℝ)
        exact_mod_cast (Nat.sub_le _ _).trans (aux_sym_8806.anti (Nat.zero_le i))
      by_cases hi' : i < iA
      · rw [if_pos hi', if_neg (by omega), add_zero]
        exact h_step_35699
      · rw [if_neg hi', zero_add]
        split_ifs with h''
        · exact hn1 (by omega)
        · exact Nat.cast_nonneg _
    · push Not at h'
      rw [AuxNs38.aux_eq_zero_lem_1643 _ h', AuxNs38.aux_eq_zero_lem_1643 _ h', add_zero]
      exact Nat.cast_nonneg _
  have hfm : Measurable fun μ => (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ :=
    (AuxNs38.measurable_lem_60 _).add (AuxNs38.measurable_lem_60 _)
  have h_step_28681 : ∀ μ < g.β, (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ = 0 := by
    intro μ hμ
    have h' : ∀ i < g.K, μ ∉ g.aux_sym_2084 i := fun i _ h => absurd (aux_lt_lem_665 h) (not_lt.mpr hμ.le)
    rw [AuxNs38.aux_eq_zero_lem_1643 _ h', AuxNs38.aux_eq_zero_lem_1643 _ h', add_zero]
  have hf1 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a),
      (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ = 1 := by
    intro μ hμ
    rw [(aux_sym_9572 μ hμ).1, (aux_sym_9572 μ hμ).2, zero_add]
  have h_step_27393 : ∀ μ ∈ Set.Ioc 0 (r * a), 0 ≤ depth F aux_sym_8806.finsetIndicatorSumDef j₀ vr μ ∧
      depth F aux_sym_8806.finsetIndicatorSumDef j₀ vr μ ≤ μ * ((aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ) := by
    rintro μ ⟨hμ0, h_step_12300⟩
    refine ⟨(aux_le_lem_7430 hD hμ0).1, (aux_le_lem_9106 hD ⟨hμ0, h_step_12300⟩).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hμ0.le
    by_cases hμβ : μ ≤ g.β
    · have hTμ : aux_sym_8806.finsetIndicatorSumDef μ = aux_sym_8806.n := by
        unfold AuxStruct14.finsetIndicatorSumDef
        rw [if_pos hμβ]
        rfl
      have h_step_52567 : aux_sym_8806.finsetIndicatorSumDef (vr * μ) = aux_sym_8806.n := by
        by_cases aux_sym_6589 : vr * μ ≤ g.β
        · unfold AuxStruct14.finsetIndicatorSumDef; rw [if_pos aux_sym_6589]; rfl
        · have hv' : vr * μ ≤ g.β * Real.exp (L * g.η) := by
            rw [h_step_714]
            nlinarith [Real.exp_pos (L * g.η)]
          obtain ⟨j, -, h_step_316, hj⟩ := aux_lem_30667 g (a := 0) (b := L) (by simpa using not_le.mp aux_sym_6589) hv'
          rw [AuxStruct14.aux_eq_lem_12448 aux_sym_8806 hj, aux_sym_8806.flat j h_step_316]
          rfl
      rw [hTμ, h_step_52567, sub_self]
      exact aux_sym_706 μ
    · obtain ⟨i, -, hi, h_step_27829⟩ := aux_lem_30667 g (a := 0) (b := aux_sym_6470) (by simpa using not_le.mp hμβ)
        (h_step_12300.trans_eq hH)
      have h_step_47289 : i < g.K := by omega
      rw [AuxStruct14.aux_eq_lem_12448 aux_sym_8806 h_step_27829, h_step_714, AuxStruct14.aux_eq_lem_12448 aux_sym_8806 (exp_mem_lem_13 L h_step_27829), h_step_29554 i h_step_47289 μ h_step_27829,
        h_step_48527 i h_step_47289 μ h_step_27829]
      by_cases h_step_18117 : i < iA
      · rw [if_pos h_step_18117, if_neg (by omega), add_zero]; unfold AuxStruct14.aux_sym_8131
        rw [Nat.cast_sub (aux_sym_8806.anti (Nat.le_add_right i L))]
      · rw [if_neg h_step_18117, if_pos ⟨not_lt.mp h_step_18117, hi⟩, h1 i (not_lt.mp h_step_18117) hi, h0 (i + L) (by omega)]
        norm_num
  have h_step_50325 : g.β ≤ r * a := by
    rw [hH]; exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have aux_sym_4586 : g.β * Real.exp (iA * g.η) ≤ r * a := by rw [hH]; exact aux_sym_4200 iA aux_sym_6470 h_step_2835
  have aux_sym_918 := integral_log_le_of_measurable_lem (f := fun μ => (aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ)
    (de := depth F aux_sym_8806.finsetIndicatorSumDef j₀ vr) (n := (aux_sym_8806.n : ℝ)) (β := g.β) (h := g.β * Real.exp (iA * g.η))
    (H := r * a) (P := (P : ℝ)) (s := s) (ϑ := ϑ) aux_sym_706 aux_sym_875 hfm h_step_28681 hf1 (aux_lem_16295 hD) h_step_27393 hβ h_step_50325
    (by positivity) aux_sym_4586 hP2 h_step_43303 aux_sym_4395 hs
  beta_reduce at aux_sym_918
  have hI1 : (∫ μ in Set.Ioc (4 * (g.β * Real.exp (iA * g.η)) / P) (g.β * Real.exp (iA * g.η)),
        min (μ * ((aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ + (g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ)) s / μ) ≤
      ∫ μ in Set.Ioi (4 * (g.β * Real.exp (iA * g.η)) / P),
        (aux_sym_8806.auxDef_13255 iA).finsetIndicatorSumDef_5 μ * min ((aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (aux_sym_8806.auxDef_13255 iA).finsetIndicatorSumDef_5 μ * min ((aux_sym_8806.auxDef_13255 iA).auxDef_6692 μ * μ) s / μ)]
    · apply setIntegral_mono_set (AuxNs38.integrable_lem_33 _ hs0 _) _ Set.Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact AuxNs38.aux_le_lem_415 _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [aux_sym_4786 μ hμ.2, add_zero, AuxNs38.aux_eq_lem_6727 _ (fun _ => rfl) hs0, mul_comm]
  have hI2 : (∫ μ in Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), min μ s / μ) ≤
      ∫ μ in Set.Ioi (4 * (r * a) / P), (g.aux_sym_4361 iA aux_sym_6470).finsetIndicatorSumDef_5 μ * min ((g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (g.aux_sym_4361 iA aux_sym_6470).finsetIndicatorSumDef_5 μ * min ((g.aux_sym_4361 iA aux_sym_6470).auxDef_6692 μ * μ) s / μ)]
    · have hsub : Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a) ⊆ Set.Ioi (4 * (r * a) / P) :=
        fun μ hμ => lt_of_le_of_lt h_step_43303 hμ.1
      apply setIntegral_mono_set (AuxNs38.integrable_lem_33 _ hs0 _) _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact AuxNs38.aux_le_lem_415 _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [AuxNs38.aux_eq_lem_6727 _ (fun _ => rfl) hs0, (aux_sym_9572 μ hμ).1, one_mul]
  have aux_sym_10825 := (aux_sym_8806.auxDef_13255 iA).integral_le_lem_11 (hi := g.β * Real.exp (iA * g.η)) (P := P) hs0 (by omega)
    (by positivity)
  have G2 := (g.aux_sym_4361 iA aux_sym_6470).integral_le_lem_11 (hi := r * a) (P := P) hs0 (by omega) h_step_41758.le
  linarith

end aux_sym_9833
