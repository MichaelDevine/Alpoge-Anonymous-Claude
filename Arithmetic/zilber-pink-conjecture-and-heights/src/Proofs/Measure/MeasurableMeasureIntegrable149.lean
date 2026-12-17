module
public import Proofs.Measure.MeasurableMeasureZmod67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 MeasureTheory

theorem aux_sym_6503.measurable_lem_110 (g : aux_sym_6503) (i : ℕ) : MeasurableSet (g.aux_sym_2084 i) := measurableSet_Ioc

theorem aux_sym_6503.exp_eq_lem_70 (g : aux_sym_6503) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem aux_sym_6503.aux_lem_23971 (g : aux_sym_6503) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  rw [Set.disjoint_left]
  intro μ h_step_27829 h_step_14393
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h_step_27829 h_step_14393
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this g.fld_2681.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.fld_2271.le
  linarith [h_step_27829.2, h_step_14393.1]

theorem AuxNs38.aux_eq_lem_14186 {g : aux_sym_6503} (S : AuxNs38 g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i₀) :
    S.finsetIndicatorSumDef_5 μ = S.φ i₀ := by
  unfold AuxNs38.finsetIndicatorSumDef_5
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ aux_sym_8036
    have : μ ∉ g.aux_sym_2084 i := fun h => Set.disjoint_left.mp (g.aux_lem_23971 aux_sym_8036) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem AuxNs38.aux_eq_lem_3874 {g : aux_sym_6503} (S : AuxNs38 g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i₀) :
    S.auxDef_6692 μ = S.f i₀ := by
  unfold AuxNs38.auxDef_6692
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ aux_sym_8036
    have : μ ∉ g.aux_sym_2084 i := fun h => Set.disjoint_left.mp (g.aux_lem_23971 aux_sym_8036) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem AuxNs38.aux_eq_zero_lem_350 {g : aux_sym_6503} (S : AuxNs38 g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    S.finsetIndicatorSumDef_5 μ = 0 := by
  unfold AuxNs38.finsetIndicatorSumDef_5
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem AuxNs38.aux_lem_26130 {g : aux_sym_6503} (S : AuxNs38 g) (s μ : ℝ) :
    S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.aux_sym_2084 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [S.aux_eq_lem_14186 hi₀ hμ, S.aux_eq_lem_3874 hi₀ hμ, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ aux_sym_8036
      have : μ ∉ g.aux_sym_2084 i := fun h' => Set.disjoint_left.mp (g.aux_lem_23971 aux_sym_8036) h' hμ
      simp [Set.indicator_apply, this]
    · intro h'; exact absurd (Finset.mem_range.mpr hi₀) h'
  · push_neg at h
    rw [S.aux_eq_zero_lem_350 h, zero_mul, zero_div]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem aux_sym_6503.exp_le_lem_69 (g : aux_sym_6503) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.fld_2681]; linarith [g.fld_1681])
  rw [abs_of_pos g.fld_2681] at h
  have h1 := (le_abs_self _).trans h
  exact ⟨h1, by linarith [g.fld_1681]⟩

theorem AuxNs38.integrable_lem_58 {g : aux_sym_6503} (S : AuxNs38 g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.aux_sym_2084 i) := by
  have hlo : 0 < g.β * Real.exp (i * g.η) := mul_pos g.fld_2271 (Real.exp_pos _)
  have hc : ContinuousOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    · intro x hx; exact (lt_of_lt_of_le hlo hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem AuxNs38.integral_exp_le_lem_2 {g : aux_sym_6503} (S : AuxNs38 g) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∫ μ in g.aux_sym_2084 i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤
      g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s + 2 * g.η ^ 2 * s := by
  have hη := g.fld_2681
  obtain ⟨h_step_34010, -⟩ := g.exp_le_lem_69
  have hint := S.integrable_lem_58 s i
  have aux_sym_10764 := g.exp_eq_lem_70 i
  set lo := g.β * Real.exp (i * g.η) with h_step_55239
  have hlo : 0 < lo := mul_pos g.fld_2271 (Real.exp_pos _)
  have h_step_41141 : g.aux_sym_2084 i = Set.Ioc lo (lo * Real.exp g.η) := by rw [← aux_sym_10764]; rfl
  rw [h_step_41141] at hint ⊢
  set m := min ((S.f i : ℝ) * lo) s with h_step_11530
  have h_step_1004 : (0 : ℝ) ≤ S.φ i := NNReal.coe_nonneg _
  have hφ1 : (S.φ i : ℝ) ≤ 1 := by exact_mod_cast S.fld_1363 i
  have aux_sym_706 : (0 : ℝ) ≤ S.f i := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := le_min (mul_nonneg aux_sym_706 hlo.le) hs
  have hms : m ≤ s := min_le_right _ _
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have aux_sym_2202 : ∀ μ ∈ Set.Ioc lo (lo * Real.exp g.η),
      (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤ ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by
    intro μ hμ
    have hμ0 : 0 < μ := hlo.trans hμ.1
    have h1 : min ((S.f i : ℝ) * μ) s ≤ Real.exp g.η * m := by
      rcases le_total ((S.f i : ℝ) * lo) s with h | h
      · rw [h_step_11530, min_eq_left h]
        calc min ((S.f i : ℝ) * μ) s ≤ (S.f i : ℝ) * μ := min_le_left _ _
          _ ≤ (S.f i : ℝ) * (lo * Real.exp g.η) := mul_le_mul_of_nonneg_left hμ.2 aux_sym_706
          _ = Real.exp g.η * ((S.f i : ℝ) * lo) := by ring
      · rw [h_step_11530, min_eq_right h]
        calc min ((S.f i : ℝ) * μ) s ≤ s := min_le_right _ _
          _ ≤ Real.exp g.η * s := le_mul_of_one_le_left hs he1
    rw [div_eq_mul_inv]
    calc (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s * μ⁻¹ ≤ (S.φ i : ℝ) * (Real.exp g.η * m) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h_step_1004) (inv_nonneg.mpr hμ0.le)
      _ = ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by ring
  have h_step_13889 : IntegrableOn (fun μ : ℝ => ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹)
      (Set.Ioc lo (lo * Real.exp g.η)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
  have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
  have key : (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (2 * g.η) := by
    have hA : (S.φ i : ℝ) * m ≤ s := by nlinarith
    calc (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (Real.exp g.η - 1) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ s * (2 * g.η) := mul_le_mul_of_nonneg_left h_step_34010 hs
  calc ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
      ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ :=
        setIntegral_mono_on hint h_step_13889 measurableSet_Ioc aux_sym_2202
    _ = ((S.φ i : ℝ) * Real.exp g.η * m) * g.η := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
    _ ≤ g.η * S.φ i * m + 2 * g.η ^ 2 * s := by
        nlinarith [mul_le_mul_of_nonneg_left key hη.le]

theorem AuxNs38.integral_exp_le_lem_15 {g : aux_sym_6503} (S : AuxNs38 g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) (i : ℕ) :
    ∫ μ in Set.Ioi (4 * hi / P), (g.aux_sym_2084 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ ≤
      (if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s else 0) + 2 * g.η ^ 2 * s := by
  have hη := g.fld_2681
  rw [integral_indicator (g.measurable_lem_110 i), Measure.restrict_restrict (g.measurable_lem_110 i)]
  have h2 : 0 ≤ 2 * g.η ^ 2 * s := by positivity
  split_ifs with h
  · calc ∫ μ in g.aux_sym_2084 i ∩ Set.Ioi (4 * hi / P), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
        ≤ ∫ μ in g.aux_sym_2084 i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ := by
          refine setIntegral_mono_set (S.integrable_lem_58 s i) ?_ Set.inter_subset_left.eventuallyLE
          refine (ae_restrict_iff' (g.measurable_lem_110 i)).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
          simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ
          have hμ0 : 0 < μ := (mul_pos g.fld_2271 (Real.exp_pos _)).trans hμ.1
          exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
            (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
      _ ≤ _ := S.integral_exp_le_lem_2 hs i
  · have hempty : g.aux_sym_2084 i ∩ Set.Ioi (4 * hi / P) = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hμ
      simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ
      rw [g.exp_eq_lem_70 i] at hμ
      push_neg at h
      obtain ⟨-, he⟩ := g.exp_le_lem_69
      have h3 : 0 ≤ 3 * hi / P := div_nonneg (by linarith) (Nat.cast_nonneg _)
      have h4 := mul_lt_mul_of_pos_right h (Real.exp_pos g.η)
      have h5 := mul_le_mul_of_nonneg_left he h3
      have aux_sym_10106 : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [hμ.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    linarith

theorem AuxNs38.integral_le_lem_11 {g : aux_sym_6503} (S : AuxNs38 g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) :
    (∫ μ in Set.Ioi (4 * hi / P), S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ) - 2 * g.η * s * (g.K * g.η) ≤
      S.aux_sym_5421 hi s P := by
  have h_step_55675 : (fun μ => S.finsetIndicatorSumDef_5 μ * min (S.auxDef_6692 μ * μ) s / μ) = fun μ =>
      ∑ i ∈ Finset.range g.K, (g.aux_sym_2084 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ :=
    funext fun μ => S.aux_lem_26130 s μ
  rw [h_step_55675, integral_finset_sum _ (fun i _ =>
    ((S.integrable_lem_58 s i).integrable_indicator (g.measurable_lem_110 i)).integrableOn)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range g.K) => S.integral_exp_le_lem_15 hs hP hhi i
  rw [sub_le_iff_le_add]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, AuxNs38.aux_sym_5421, Finset.sum_filter]
  ring

end aux_sym_9833
