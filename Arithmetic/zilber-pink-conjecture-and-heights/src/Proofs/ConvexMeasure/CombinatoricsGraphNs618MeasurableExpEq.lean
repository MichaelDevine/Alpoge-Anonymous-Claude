module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville MeasureTheory

theorem CoreArithmeticNs2422.measurable_exp_eq_lem_6 (g : CoreArithmeticNs2422) (i : ℕ) : MeasurableSet (g.absDef_114 i) := measurableSet_Ioc

theorem CoreArithmeticNs2422.exp_eq_lem_98 (g : CoreArithmeticNs2422) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem CoreArithmeticNs2422.disjoint_le_lem_14 (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  rw [Set.disjoint_left]
  intro μ h_step_hyp_31552 h_log_height_le_hyp_6
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h_step_hyp_31552 h_log_height_le_hyp_6
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.val_fld_5168.le
  linarith [h_step_hyp_31552.2, h_log_height_le_hyp_6.1]

theorem WittSubspaceNs8.convex_measure_eq_lem_6548 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i₀) :
    S.sumDef_578 μ = S.φ i₀ := by
  unfold WittSubspaceNs8.sumDef_578
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ coeff_ne_zero_of_val_lem
    have : μ ∉ g.absDef_114 i := fun h => Set.disjoint_left.mp (g.disjoint_le_lem_14 coeff_ne_zero_of_val_lem) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem WittSubspaceNs8.convex_measure_eq_lem_1812 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i₀) :
    S.convexMeasureDef_420 μ = S.f i₀ := by
  unfold WittSubspaceNs8.convexMeasureDef_420
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ coeff_ne_zero_of_val_lem
    have : μ ∉ g.absDef_114 i := fun h => Set.disjoint_left.mp (g.disjoint_le_lem_14 coeff_ne_zero_of_val_lem) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem WittSubspaceNs8.convex_measure_eq_zero_lem_196 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    S.sumDef_578 μ = 0 := by
  unfold WittSubspaceNs8.sumDef_578
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem WittSubspaceNs8.convex_measure_eq_lem_5958 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (s μ : ℝ) :
    S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.absDef_114 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [S.convex_measure_eq_lem_6548 hi₀ hμ, S.convex_measure_eq_lem_1812 hi₀ hμ, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ coeff_ne_zero_of_val_lem
      have : μ ∉ g.absDef_114 i := fun h' => Set.disjoint_left.mp (g.disjoint_le_lem_14 coeff_ne_zero_of_val_lem) h' hμ
      simp [Set.indicator_apply, this]
    · intro h'; exact absurd (Finset.mem_range.mpr hi₀) h'
  · push_neg at h
    rw [S.convex_measure_eq_zero_lem_196 h, zero_mul, zero_div]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem CoreArithmeticNs2422.exp_le_lem_138 (g : CoreArithmeticNs2422) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.val_fld_6058]; linarith [g.prop_fld_1322])
  rw [abs_of_pos g.val_fld_6058] at h
  have h1 := (le_abs_self _).trans h
  exact ⟨h1, by linarith [g.prop_fld_1322]⟩

theorem WittSubspaceNs8.integrable_eq_lem_152 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.absDef_114 i) := by
  have hlo : 0 < g.β * Real.exp (i * g.η) := mul_pos g.val_fld_5168 (Real.exp_pos _)
  have hc : ContinuousOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    · intro x hx; exact (lt_of_lt_of_le hlo hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem WittSubspaceNs8.exp_integral_le_lem_2 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∫ μ in g.absDef_114 i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤
      g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s + 2 * g.η ^ 2 * s := by
  have hη := g.val_fld_6058
  obtain ⟨h_exp_le_hyp_80, -⟩ := g.exp_le_lem_138
  have hint := S.integrable_eq_lem_152 s i
  have mvpoly_poly_ideal_exists_lem_42 := g.exp_eq_lem_98 i
  set lo := g.β * Real.exp (i * g.η) with h_step_hyp_62390
  have hlo : 0 < lo := mul_pos g.val_fld_5168 (Real.exp_pos _)
  have h_eq_hyp_7156 : g.absDef_114 i = Set.Ioc lo (lo * Real.exp g.η) := by rw [← mvpoly_poly_ideal_exists_lem_42]; rfl
  rw [h_eq_hyp_7156] at hint ⊢
  set m := min ((S.f i : ℝ) * lo) s with h_eq_hyp_2040
  have h_ne_zero_hyp_34 : (0 : ℝ) ≤ S.φ i := NNReal.coe_nonneg _
  have hφ1 : (S.φ i : ℝ) ≤ 1 := by exact_mod_cast S.prop_fld_1072 i
  have core_arithmetic_eq_zero_lem_46 : (0 : ℝ) ≤ S.f i := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := le_min (mul_nonneg core_arithmetic_eq_zero_lem_46 hlo.le) hs
  have hms : m ≤ s := min_le_right _ _
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have matrix_linear_exists_lem_288 : ∀ μ ∈ Set.Ioc lo (lo * Real.exp g.η),
      (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤ ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by
    intro μ hμ
    have hμ0 : 0 < μ := hlo.trans hμ.1
    have h1 : min ((S.f i : ℝ) * μ) s ≤ Real.exp g.η * m := by
      rcases le_total ((S.f i : ℝ) * lo) s with h | h
      · rw [h_eq_hyp_2040, min_eq_left h]
        calc min ((S.f i : ℝ) * μ) s ≤ (S.f i : ℝ) * μ := min_le_left _ _
          _ ≤ (S.f i : ℝ) * (lo * Real.exp g.η) := mul_le_mul_of_nonneg_left hμ.2 core_arithmetic_eq_zero_lem_46
          _ = Real.exp g.η * ((S.f i : ℝ) * lo) := by ring
      · rw [h_eq_hyp_2040, min_eq_right h]
        calc min ((S.f i : ℝ) * μ) s ≤ s := min_le_right _ _
          _ ≤ Real.exp g.η * s := le_mul_of_one_le_left hs he1
    rw [div_eq_mul_inv]
    calc (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s * μ⁻¹ ≤ (S.φ i : ℝ) * (Real.exp g.η * m) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_34) (inv_nonneg.mpr hμ0.le)
      _ = ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by ring
  have h_integrable_hyp_38 : IntegrableOn (fun μ : ℝ => ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹)
      (Set.Ioc lo (lo * Real.exp g.η)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
  have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
  have key : (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (2 * g.η) := by
    have hA : (S.φ i : ℝ) * m ≤ s := by nlinarith
    calc (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (Real.exp g.η - 1) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ s * (2 * g.η) := mul_le_mul_of_nonneg_left h_exp_le_hyp_80 hs
  calc ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
      ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ :=
        setIntegral_mono_on hint h_integrable_hyp_38 measurableSet_Ioc matrix_linear_exists_lem_288
    _ = ((S.φ i : ℝ) * Real.exp g.η * m) * g.η := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
    _ ≤ g.η * S.φ i * m + 2 * g.η ^ 2 * s := by
        nlinarith [mul_le_mul_of_nonneg_left key hη.le]

theorem WittSubspaceNs8.exp_integral_le_lem_18 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) (i : ℕ) :
    ∫ μ in Set.Ioi (4 * hi / P), (g.absDef_114 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ ≤
      (if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s else 0) + 2 * g.η ^ 2 * s := by
  have hη := g.val_fld_6058
  rw [integral_indicator (g.measurable_exp_eq_lem_6 i), Measure.restrict_restrict (g.measurable_exp_eq_lem_6 i)]
  have h2 : 0 ≤ 2 * g.η ^ 2 * s := by positivity
  split_ifs with h
  · calc ∫ μ in g.absDef_114 i ∩ Set.Ioi (4 * hi / P), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
        ≤ ∫ μ in g.absDef_114 i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ := by
          refine setIntegral_mono_set (S.integrable_eq_lem_152 s i) ?_ Set.inter_subset_left.eventuallyLE
          refine (ae_restrict_iff' (g.measurable_exp_eq_lem_6 i)).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
          simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ
          have hμ0 : 0 < μ := (mul_pos g.val_fld_5168 (Real.exp_pos _)).trans hμ.1
          exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
            (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
      _ ≤ _ := S.exp_integral_le_lem_2 hs i
  · have hempty : g.absDef_114 i ∩ Set.Ioi (4 * hi / P) = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hμ
      simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ
      rw [g.exp_eq_lem_98 i] at hμ
      push_neg at h
      obtain ⟨-, he⟩ := g.exp_le_lem_138
      have h3 : 0 ≤ 3 * hi / P := div_nonneg (by linarith) (Nat.cast_nonneg _)
      have h4 := mul_lt_mul_of_pos_right h (Real.exp_pos g.η)
      have h5 := mul_le_mul_of_nonneg_left he h3
      have core_arithmetic_eq_lem_23628 : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [hμ.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    linarith

theorem WittSubspaceNs8.integral_le_lem_40 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) :
    (∫ μ in Set.Ioi (4 * hi / P), S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ) - 2 * g.η * s * (g.K * g.η) ≤
      S.wittSubspaceDef_534 hi s P := by
  have h_eq_hyp_9734 : (fun μ => S.sumDef_578 μ * min (S.convexMeasureDef_420 μ * μ) s / μ) = fun μ =>
      ∑ i ∈ Finset.range g.K, (g.absDef_114 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ :=
    funext fun μ => S.convex_measure_eq_lem_5958 s μ
  rw [h_eq_hyp_9734, integral_finset_sum _ (fun i _ =>
    ((S.integrable_eq_lem_152 s i).integrable_indicator (g.measurable_exp_eq_lem_6 i)).integrableOn)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range g.K) => S.exp_integral_le_lem_18 hs hP hhi i
  rw [sub_le_iff_le_add]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, WittSubspaceNs8.wittSubspaceDef_534, Finset.sum_filter]
  ring

end AnalyticZeroFree
