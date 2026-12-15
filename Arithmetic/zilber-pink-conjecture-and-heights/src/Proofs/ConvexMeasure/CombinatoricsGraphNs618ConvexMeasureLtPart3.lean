module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.ConvexMeasure.AnalyticZeroFreeDepth
public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegralMeasurableMono
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableExpEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree
open PlacedTensorLiouville MeasureTheory

private theorem convex_measure_lt_lem_194 {g : CoreArithmeticNs2422} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) :
    i = j := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, g.β * Real.exp (a * g.η) < μ → μ ≤ g.β * Real.exp ((b + 1) * g.η) → a < b + 1 := by
    intro a b h1 h2
    have h3 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) :=
      lt_of_mul_lt_mul_left (h1.trans_le h2) g.val_fld_5168.le
    rw [Real.exp_lt_exp] at h3
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.val_fld_6058.le
    exact_mod_cast h4
  have := key i j hi.1 hj.2
  have := key j i hj.1 hi.2
  omega

private theorem exp_le_lem_334 {g : CoreArithmeticNs2422} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) : g.β < μ := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ
  calc g.β ≤ g.β * Real.exp (i * g.η) :=
        le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le))
    _ < μ := hμ.1

private theorem exp_subset_lem {g : CoreArithmeticNs2422} {i : ℕ} (hi : i < g.K) :
    g.absDef_114 i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  intro μ hμ
  refine ⟨exp_le_lem_334 hμ, ?_⟩
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ
  have h_step_hyp_53404 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
  exact hμ.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_hyp_53404 g.val_fld_6058.le)) g.val_fld_5168.le)

private theorem log_lt_lem_50 (g : CoreArithmeticNs2422) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.absDef_114 i := by
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  set x := Real.log (μ / g.β) / g.η with hx
  have h_step_hyp_35130 : μ = g.β * Real.exp (x * g.η) := by
    rw [hx, div_mul_cancel₀ _ hη.ne', Real.exp_log (div_pos hμ hβ)]
    field_simp
  have hax : (a : ℝ) < x := by
    rw [h_step_hyp_35130] at h1
    have := lt_of_mul_lt_mul_left h1 hβ.le
    rw [Real.exp_lt_exp] at this
    exact lt_of_mul_lt_mul_right this hη.le
  have hxb : x ≤ b := by
    rw [h_step_hyp_35130] at h2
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
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc, hcast]
  rw [h_step_hyp_35130]
  constructor
  · apply mul_lt_mul_of_pos_left _ hβ
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith) hη
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le

private theorem exp_mem_lem_6 {g : CoreArithmeticNs2422} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) :
    Real.exp (L * g.η) * μ ∈ g.absDef_114 (i + L) := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ ⊢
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

private theorem sum_mem_lem_1892 (g : CoreArithmeticNs2422) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) :
    ∑ j ∈ Finset.range g.K, c j * (g.absDef_114 j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ g.absDef_114 j := fun h => hj (convex_measure_lt_lem_194 h hμ)
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

private theorem sum_eq_zero_lem_32 (g : CoreArithmeticNs2422) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    ∑ j ∈ Finset.range g.K, c j * (g.absDef_114 j).indicator 1 μ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

private theorem WittSubspaceNs8.convex_measure_eq_lem_5478 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {i : ℕ} (hi : i < g.K) {μ : ℝ}
    (hμ : μ ∈ g.absDef_114 i) : S.convexMeasureDef_420 μ = S.f i := by
  unfold WittSubspaceNs8.convexMeasureDef_420
  exact sum_mem_lem_1892 g (fun j => (S.f j : ℝ)) hi hμ

private theorem WittSubspaceNs8.convex_measure_eq_zero_lem_846 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    S.convexMeasureDef_420 μ = 0 := by
  unfold WittSubspaceNs8.convexMeasureDef_420
  exact sum_eq_zero_lem_32 g (fun j => (S.f j : ℝ)) hμ

private theorem WittSubspaceNs8.convex_measure_eq_zero_lem_792 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    S.sumDef_578 μ = 0 := by
  unfold WittSubspaceNs8.sumDef_578
  exact sum_eq_zero_lem_32 g (fun j => (S.φ j : ℝ)) hμ

private theorem WittSubspaceNs8.convex_measure_le_lem_3270 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (μ : ℝ) : 0 ≤ S.convexMeasureDef_420 μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem WittSubspaceNs8.convex_measure_exists_lem_84 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (μ : ℝ) : 0 ≤ S.sumDef_578 μ ∧ S.sumDef_578 μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.convex_measure_eq_lem_6548 hi hμ]
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast S.prop_fld_1072 i⟩
  · push Not at h
    rw [S.convex_measure_eq_zero_lem_792 h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem WittSubspaceNs8.measurable_eq_lem_94 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) : Measurable S.convexMeasureDef_420 := by
  unfold WittSubspaceNs8.convexMeasureDef_420
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem WittSubspaceNs8.measurable_le_lem_22 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) : Measurable S.sumDef_578 := by
  unfold WittSubspaceNs8.sumDef_578
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem WittSubspaceNs8.convex_measure_eq_lem_3078 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s = min (S.convexMeasureDef_420 μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.convex_measure_eq_lem_6548 hi hμ, hφ i]
    simp
  · push Not at h
    rw [S.convex_measure_eq_zero_lem_792 h, S.convex_measure_eq_zero_lem_846 h]
    simp [min_eq_left hs]

private theorem WittSubspaceNs8.integrable_eq_lem_82 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun μ => S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ) (Set.Ioi c) := by
  have hmeas : Measurable (fun μ => S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ) :=
    (S.measurable_le_lem_22.mul ((S.measurable_eq_lem_94.mul measurable_id).min measurable_const)).div measurable_id
  have hind : (fun μ => S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator
        (fun μ => S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ) := by
    funext μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      have : ∀ i < g.K, μ ∉ g.absDef_114 i := fun i hi h => hμ (exp_subset_lem hi h)
      rw [S.convex_measure_eq_zero_lem_792 this, zero_mul, zero_div]
  have hon : IntegrableOn (fun μ => S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ)
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
    refine Measure.integrableOn_of_bounded (M := s / g.β) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hμ0 : 0 < μ := g.val_fld_5168.trans hμ.1
    obtain ⟨h0, h1⟩ := S.convex_measure_exists_lem_84 μ
    have hm0 : 0 ≤ min (S.convexMeasureDef_420 μ * μ) s := le_min (mul_nonneg (S.convex_measure_le_lem_3270 μ) hμ0.le) hs
    have hm1 : min (S.convexMeasureDef_420 μ * μ) s ≤ s := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg h0 hm0) hμ0.le)]
    calc S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ ≤ s / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          nlinarith
      _ ≤ s / g.β := div_le_div_of_nonneg_left hs g.val_fld_5168 hμ.1.le
  rw [hind]
  exact (hon.integrable_indicator measurableSet_Ioc).integrableOn

private theorem WittSubspaceNs8.convex_measure_le_lem_188 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    0 ≤ S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ :=
  div_nonneg (mul_nonneg (S.convex_measure_exists_lem_84 μ).1 (le_min (mul_nonneg (S.convex_measure_le_lem_3270 μ) hμ.le) hs)) hμ.le

private theorem TowerConstants.core_arithmetic_eq_lem_19272 {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 j) :
    t.IsSumLePred6 μ = t.scheme_eq_lem_284 j := by
  unfold TowerConstants.IsSumLePred6
  split_ifs with hle
  · exact absurd hle (not_le.mpr (exp_le_lem_334 hμ))
  by_cases hj : j < g.K
  · exact sum_mem_lem_1892 g (fun i => (t.scheme_eq_lem_284 i : ℝ)) hj hμ
  · rw [sum_eq_zero_lem_32 g _ (fun i hi h => hj (by rwa [convex_measure_lt_lem_194 h hμ] at hi)),
      t.zero j (not_lt.mp hj)]
    simp

theorem convex_measure_prop_of_exp_lem_6 {g : CoreArithmeticNs2422} {L : ℕ} (scheme_eq_lem_284 : TowerConstants g L) {iA artinGaloisDef_970 : ℕ} (hK : g.K ≤ 2 * L) (hL : L ≤ iA)
    (h_step_hyp_3272 : iA ≤ artinGaloisDef_970) (htA : artinGaloisDef_970 ≤ g.K) (h1 : ∀ i, iA ≤ i → i < artinGaloisDef_970 → scheme_eq_lem_284.scheme_eq_lem_284 i = 1) (h0 : ∀ i, artinGaloisDef_970 ≤ i → scheme_eq_lem_284.scheme_eq_lem_284 i = 0)
    {r m c M j₀ vr a top : ℝ} {F : ℝ → ℝ} (hD : MeasurableMonoStruct r scheme_eq_lem_284.n F scheme_eq_lem_284.IsSumLePred6 m c M j₀ vr a top)
    (h_step_hyp_868 : vr = Real.exp (L * g.η)) (prop_fld_236 : j₀ = g.β * vr) (hH : r * a = g.β * Real.exp (artinGaloisDef_970 * g.η))
    {P : ℕ} (hP : 2 ≤ P) (h_le_hyp_12056 : 4 * (r * a) / P ≤ g.β * Real.exp (iA * g.η)) {s ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ)
    (hs : s = depth F scheme_eq_lem_284.IsSumLePred6 j₀ vr (r * a / P) ∨ (s = 0 ∧ depth F scheme_eq_lem_284.IsSumLePred6 j₀ vr (r * a / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (r * a / P), depth F scheme_eq_lem_284.IsSumLePred6 j₀ vr μ / μ) -
        4 * scheme_eq_lem_284.n * (g.β * Real.exp (iA * g.η)) / P - ϑ * Real.log (r * a / g.β) -
        4 * g.η * s * (g.K * g.η) ≤
      (g.convexMeasureDef_346 iA artinGaloisDef_970).wittSubspaceDef_534 (r * a) s P + (scheme_eq_lem_284.convexMeasureDef_840 iA).wittSubspaceDef_534 (g.β * Real.exp (iA * g.η)) s P -
        s * Real.log P := by
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h_norm_lt_hyp_74 : 0 < r * a := by rw [hH]; positivity
  have hs0 : 0 ≤ s := by
    rcases hs with hs | ⟨hs, _⟩
    · rw [hs]; exact (convex_measure_le_lem_3062 hD (div_pos h_norm_lt_hyp_74 hP0)).1
    · rw [hs]
  have matrix_linear_eq_lem_5150 : ∀ x y : ℕ, x ≤ y → g.β * Real.exp (x * g.η) ≤ g.β * Real.exp (y * g.η) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hη.le))
      hβ.le
  have h_le_hyp_8228 : ∀ i < g.K, ∀ μ ∈ g.absDef_114 i,
      (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ = if i < iA then (scheme_eq_lem_284.card_le_lem_910 i : ℝ) else 0 := by
    intro i hi μ hμ
    rw [WittSubspaceNs8.convex_measure_eq_lem_5478 _ hi hμ]
    by_cases h' : i < iA <;> simp [TowerConstants.convexMeasureDef_840, h']
  have h_prime_spectrum_val_lt_hyp : ∀ i < g.K, ∀ μ ∈ g.absDef_114 i,
      (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ = if iA ≤ i ∧ i < artinGaloisDef_970 then (1 : ℝ) else 0 := by
    intro i hi μ hμ
    rw [WittSubspaceNs8.convex_measure_eq_lem_5478 _ hi hμ]
    by_cases h' : iA ≤ i ∧ i < artinGaloisDef_970 <;> simp [CoreArithmeticNs2422.convexMeasureDef_346, h']
  have hn1 : iA < artinGaloisDef_970 → (1 : ℝ) ≤ scheme_eq_lem_284.n := by
    intro hlt
    have e2 : scheme_eq_lem_284.scheme_eq_lem_284 iA ≤ scheme_eq_lem_284.scheme_eq_lem_284 0 := scheme_eq_lem_284.anti (Nat.zero_le iA)
    rw [h1 iA le_rfl hlt] at e2
    show (1 : ℝ) ≤ (scheme_eq_lem_284.scheme_eq_lem_284 0 : ℝ)
    exact_mod_cast e2
  have val_fld_2864 : ∀ μ, μ ≤ g.β * Real.exp (iA * g.η) → (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ = 0 := by
    intro μ hμ
    by_cases h' : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := h'
      rw [h_prime_spectrum_val_lt_hyp i hi μ h_step_hyp_31552, if_neg]
      rintro ⟨hi1, -⟩
      have hlo : g.β * Real.exp (i * g.η) < μ := by
        simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h_step_hyp_31552
        exact h_step_hyp_31552.1
      linarith [matrix_linear_eq_lem_5150 iA i hi1]
    · push Not at h'
      exact WittSubspaceNs8.convex_measure_eq_zero_lem_846 _ h'
  have val_fld_5822 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ = 1 ∧
      (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ = 0 := by
    rintro μ ⟨hlo, hhi⟩
    obtain ⟨i, hi1, norm_le_lem_352, h_step_hyp_31552⟩ := log_lt_lem_50 g hlo (hhi.trans_eq hH)
    have h_step_hyp_53404 : i < g.K := by omega
    rw [h_prime_spectrum_val_lt_hyp i h_step_hyp_53404 μ h_step_hyp_31552, h_le_hyp_8228 i h_step_hyp_53404 μ h_step_hyp_31552]
    simp [not_lt.mpr hi1, hi1, norm_le_lem_352]
  have core_arithmetic_eq_zero_lem_46 : ∀ μ, 0 ≤ (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ := fun μ =>
    add_nonneg (WittSubspaceNs8.convex_measure_le_lem_3270 _ μ) (WittSubspaceNs8.convex_measure_le_lem_3270 _ μ)
  have matrix_eq_lem_224 : ∀ μ, (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ ≤ scheme_eq_lem_284.n := by
    intro μ
    by_cases h' : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := h'
      rw [h_le_hyp_8228 i hi μ h_step_hyp_31552, h_prime_spectrum_val_lt_hyp i hi μ h_step_hyp_31552]
      have h_card_eq_hyp_52 : (scheme_eq_lem_284.card_le_lem_910 i : ℝ) ≤ scheme_eq_lem_284.n := by
        show (scheme_eq_lem_284.card_le_lem_910 i : ℝ) ≤ (scheme_eq_lem_284.scheme_eq_lem_284 0 : ℝ)
        exact_mod_cast (Nat.sub_le _ _).trans (scheme_eq_lem_284.anti (Nat.zero_le i))
      by_cases hi' : i < iA
      · rw [if_pos hi', if_neg (by omega), add_zero]
        exact h_card_eq_hyp_52
      · rw [if_neg hi', zero_add]
        split_ifs with h''
        · exact hn1 (by omega)
        · exact Nat.cast_nonneg _
    · push Not at h'
      rw [WittSubspaceNs8.convex_measure_eq_zero_lem_846 _ h', WittSubspaceNs8.convex_measure_eq_zero_lem_846 _ h', add_zero]
      exact Nat.cast_nonneg _
  have hfm : Measurable fun μ => (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ :=
    (WittSubspaceNs8.measurable_eq_lem_94 _).add (WittSubspaceNs8.measurable_eq_lem_94 _)
  have h_lt_hyp_1162 : ∀ μ < g.β, (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ = 0 := by
    intro μ hμ
    have h' : ∀ i < g.K, μ ∉ g.absDef_114 i := fun i _ h => absurd (exp_le_lem_334 h) (not_lt.mpr hμ.le)
    rw [WittSubspaceNs8.convex_measure_eq_zero_lem_846 _ h', WittSubspaceNs8.convex_measure_eq_zero_lem_846 _ h', add_zero]
  have hf1 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a),
      (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ = 1 := by
    intro μ hμ
    rw [(val_fld_5822 μ hμ).1, (val_fld_5822 μ hμ).2, zero_add]
  have h_deriv_ne_zero_hyp_6 : ∀ μ ∈ Set.Ioc 0 (r * a), 0 ≤ depth F scheme_eq_lem_284.IsSumLePred6 j₀ vr μ ∧
      depth F scheme_eq_lem_284.IsSumLePred6 j₀ vr μ ≤ μ * ((scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ) := by
    rintro μ ⟨hμ0, h_step_hyp_13950⟩
    refine ⟨(convex_measure_le_lem_3062 hD hμ0).1, (convex_measure_le_lem_3742 hD ⟨hμ0, h_step_hyp_13950⟩).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hμ0.le
    by_cases hμβ : μ ≤ g.β
    · have hTμ : scheme_eq_lem_284.IsSumLePred6 μ = scheme_eq_lem_284.n := by
        unfold TowerConstants.IsSumLePred6
        rw [if_pos hμβ]
        rfl
      have h_val_lt_hyp_40 : scheme_eq_lem_284.IsSumLePred6 (vr * μ) = scheme_eq_lem_284.n := by
        by_cases core_arithmetic_eq_lem_15176 : vr * μ ≤ g.β
        · unfold TowerConstants.IsSumLePred6; rw [if_pos core_arithmetic_eq_lem_15176]; rfl
        · have hv' : vr * μ ≤ g.β * Real.exp (L * g.η) := by
            rw [h_step_hyp_868]
            nlinarith [Real.exp_pos (L * g.η)]
          obtain ⟨j, -, h_lt_hyp_4, hj⟩ := log_lt_lem_50 g (a := 0) (b := L) (by simpa using not_le.mp core_arithmetic_eq_lem_15176) hv'
          rw [TowerConstants.core_arithmetic_eq_lem_19272 scheme_eq_lem_284 hj, scheme_eq_lem_284.flat j h_lt_hyp_4]
          rfl
      rw [hTμ, h_val_lt_hyp_40, sub_self]
      exact core_arithmetic_eq_zero_lem_46 μ
    · obtain ⟨i, -, hi, h_step_hyp_31552⟩ := log_lt_lem_50 g (a := 0) (b := artinGaloisDef_970) (by simpa using not_le.mp hμβ)
        (h_step_hyp_13950.trans_eq hH)
      have h_step_hyp_53404 : i < g.K := by omega
      rw [TowerConstants.core_arithmetic_eq_lem_19272 scheme_eq_lem_284 h_step_hyp_31552, h_step_hyp_868, TowerConstants.core_arithmetic_eq_lem_19272 scheme_eq_lem_284 (exp_mem_lem_6 L h_step_hyp_31552), h_le_hyp_8228 i h_step_hyp_53404 μ h_step_hyp_31552,
        h_prime_spectrum_val_lt_hyp i h_step_hyp_53404 μ h_step_hyp_31552]
      by_cases h_lt_hyp_708 : i < iA
      · rw [if_pos h_lt_hyp_708, if_neg (by omega), add_zero]; unfold TowerConstants.card_le_lem_910
        rw [Nat.cast_sub (scheme_eq_lem_284.anti (Nat.le_add_right i L))]
      · rw [if_neg h_lt_hyp_708, if_pos ⟨not_lt.mp h_lt_hyp_708, hi⟩, h1 i (not_lt.mp h_lt_hyp_708) hi, h0 (i + L) (by omega)]
        norm_num
  have h_mem_hyp_3904 : g.β ≤ r * a := by
    rw [hH]; exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have discrLogAbsDef_4 : g.β * Real.exp (iA * g.η) ≤ r * a := by rw [hH]; exact matrix_linear_eq_lem_5150 iA artinGaloisDef_970 h_step_hyp_3272
  have PolynomialRingsNs244 := integral_prop_of_measurable_mono_lem (f := fun μ => (scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ)
    (de := depth F scheme_eq_lem_284.IsSumLePred6 j₀ vr) (n := (scheme_eq_lem_284.n : ℝ)) (β := g.β) (h := g.β * Real.exp (iA * g.η))
    (H := r * a) (P := (P : ℝ)) (s := s) (ϑ := ϑ) core_arithmetic_eq_zero_lem_46 matrix_eq_lem_224 hfm h_lt_hyp_1162 hf1 (mono_prop_lem_18 hD) h_deriv_ne_zero_hyp_6 hβ h_mem_hyp_3904
    (by positivity) discrLogAbsDef_4 hP2 h_le_hyp_12056 val_fld_2606 hs
  beta_reduce at PolynomialRingsNs244
  have hI1 : (∫ μ in Set.Ioc (4 * (g.β * Real.exp (iA * g.η)) / P) (g.β * Real.exp (iA * g.η)),
        min (μ * ((scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ + (g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ)) s / μ) ≤
      ∫ μ in Set.Ioi (4 * (g.β * Real.exp (iA * g.η)) / P),
        (scheme_eq_lem_284.convexMeasureDef_840 iA).sumDef_578 μ * min ((scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (scheme_eq_lem_284.convexMeasureDef_840 iA).sumDef_578 μ * min ((scheme_eq_lem_284.convexMeasureDef_840 iA).convexMeasureDef_420 μ * μ) s / μ)]
    · apply setIntegral_mono_set (WittSubspaceNs8.integrable_eq_lem_82 _ hs0 _) _ Set.Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact WittSubspaceNs8.convex_measure_le_lem_188 _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [val_fld_2864 μ hμ.2, add_zero, WittSubspaceNs8.convex_measure_eq_lem_3078 _ (fun _ => rfl) hs0, mul_comm]
  have hI2 : (∫ μ in Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), min μ s / μ) ≤
      ∫ μ in Set.Ioi (4 * (r * a) / P), (g.convexMeasureDef_346 iA artinGaloisDef_970).sumDef_578 μ * min ((g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (g.convexMeasureDef_346 iA artinGaloisDef_970).sumDef_578 μ * min ((g.convexMeasureDef_346 iA artinGaloisDef_970).convexMeasureDef_420 μ * μ) s / μ)]
    · have hsub : Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a) ⊆ Set.Ioi (4 * (r * a) / P) :=
        fun μ hμ => lt_of_le_of_lt h_le_hyp_12056 hμ.1
      apply setIntegral_mono_set (WittSubspaceNs8.integrable_eq_lem_82 _ hs0 _) _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact WittSubspaceNs8.convex_measure_le_lem_188 _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [WittSubspaceNs8.convex_measure_eq_lem_3078 _ (fun _ => rfl) hs0, (val_fld_5822 μ hμ).1, one_mul]
  have CoreArithmeticNs3954 := (scheme_eq_lem_284.convexMeasureDef_840 iA).integral_le_lem_40 (hi := g.β * Real.exp (iA * g.η)) (P := P) hs0 (by omega)
    (by positivity)
  have G2 := (g.convexMeasureDef_346 iA artinGaloisDef_970).integral_le_lem_40 (hi := r * a) (P := P) hs0 (by omega) h_norm_lt_hyp_74.le
  linarith

end AnalyticZeroFree
