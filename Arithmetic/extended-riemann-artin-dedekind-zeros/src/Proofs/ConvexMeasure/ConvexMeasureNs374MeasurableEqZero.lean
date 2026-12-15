module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs214MeasurableEq46
public import Proofs.ConvexMeasure.ConvexMeasureNs214ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs214ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs214AbsIntegralLe
public import Proofs.CombinatoricsGraph.ConvexMeasureNs214ExpSumLe
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

theorem measurable_eq_zero_lem_22 {η β a Δ : ℝ} (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_le_hyp_4492 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_hyp_1598 : ∀ k, 0 ≤ ψ k)
    (h_step_hyp_59594 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (expSumDef_4 η β a Δ ψ) ∧
      (∀ u, 0 ≤ expSumDef_4 η β a Δ ψ u ∧ expSumDef_4 η β a Δ ψ u ≤ sumDef_600 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → expSumDef_4 η β a Δ ψ u = 0) ∧
      (∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
        (1 - β) * sumDef_600 η β ψ ≤ expSumDef_4 η β a Δ ψ u) ∧
      eVariationOn (expSumDef_4 η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * sumDef_600 η β ψ) ∧
      sumDef_600 η β ψ * Δ / 8 ≤ ∫ u in a..a + Δ, expSumDef_4 η β a Δ ψ u ∧
      ∫ u in a..a + Δ, |expSumDef_4 η β a Δ ψ u - (∫ v in a..a + Δ, expSumDef_4 η β a Δ ψ v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, expSumDef_4 η β a Δ ψ v ∧
      ∑ s ∈ IsConvexMeasureLePred52 η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  obtain ⟨hm, hb, hsupp⟩ := ConvexMeasureNs214.measurable_eq_zero_lem_12 hη h_le_hyp_5230 h_le_hyp_4492 hΔ ha h_ne_zero_hyp_1598 h_step_hyp_59594
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
      (1 - β) * sumDef_600 η β ψ ≤ expSumDef_4 η β a Δ ψ u := fun u h1 h2 =>
    ConvexMeasureNs214.convex_measure_le_lem_2494 hη h_le_hyp_5230 h_le_hyp_4492 hΔ ha h_ne_zero_hyp_1598 h_step_hyp_59594 u h1 h2
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := ConvexMeasureNs214.abs_integral_le_of_measurable_lem hη h_le_hyp_5230 h_le_hyp_4492 hΔ hm (fun u => (hb u).1)
    (fun u => (hb u).2) polynomial_rings_le_of_mvpoly_poly_lem_152
  exact ⟨hm, hb, hsupp, polynomial_rings_le_of_mvpoly_poly_lem_152, ConvexMeasureNs214.convex_measure_le_lem_3370 hη h_le_hyp_5230 h_le_hyp_4492 hΔ ha h_ne_zero_hyp_1598 h_step_hyp_59594, m1, log_sum_prod_exists_lem,
    ConvexMeasureNs214.exp_sum_le_lem_6 hη h_le_hyp_5230 h_le_hyp_4492 ha⟩

theorem integral_le_of_integrable_measurable_lem {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g) (h0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, f u ≤ ∫ u, g u := by
  have hfi : Integrable f := hg.mono' hf (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hfg u)
  rcases le_or_gt 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT]
    calc ∫ u in Set.Ioc 0 T, f u ≤ ∫ u in Set.Ioc 0 T, g u :=
          setIntegral_mono hfi.integrableOn hg.integrableOn hfg
      _ ≤ ∫ u, g u := setIntegral_le_integral hg
          (Filter.Eventually.of_forall fun u => (h0 u).trans (hfg u))
  · rw [intervalIntegral.integral_of_ge hT.le]
    have := setIntegral_nonneg (μ := volume) (s := Set.Ioc T 0) measurableSet_Ioc
      (fun u _ => h0 u)
    have := integral_nonneg (μ := volume) fun u => (h0 u).trans (hfg u)
    linarith

theorem sum_le_lem_640 {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} (h_ne_zero_hyp_1598 : ∀ k, 0 ≤ ψ k)
    (h_step_hyp_59594 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (s : ℕ) (u : ℝ) :
    coreArithmeticDef_2130 η ψ s u ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u := by
  have hG : 0 ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u :=
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => h_ne_zero_hyp_1598 k) _
  unfold coreArithmeticDef_2130
  split_ifs with hu
  · set j := ⌊(u - (s : ℝ) * η) / η⌋₊ with hj
    by_cases h_step_hyp_15342 : ψ j = 0
    · rw [h_step_hyp_15342]; exact hG
    have h_le_hyp_13948 : ((j : ℝ) + 1) * η ≤ β := not_lt.1 fun h => h_step_hyp_15342 (h_step_hyp_59594 j h)
    have hq : 0 ≤ (u - (s : ℝ) * η) / η := div_nonneg (by linarith) hη.le
    have h_le_hyp_8252 : j ∈ Finset.range (⌊β / η⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ hη]; nlinarith
    have hmem : u ∈ Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η) := by
      have h1 : (j : ℝ) ≤ (u - (s : ℝ) * η) / η := Nat.floor_le hq
      have h2 : (u - (s : ℝ) * η) / η < j + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hη] at h1; rw [div_lt_iff₀ hη] at h2
      constructor <;> nlinarith
    calc ψ j = (Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η)).indicator (fun _ => ψ j) u :=
          (Set.indicator_of_mem hmem (fun _ => ψ j)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ =>
          (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u)
          (fun k _ => Set.indicator_nonneg (fun _ _ => h_ne_zero_hyp_1598 k) _) h_le_hyp_8252
  · exact hG

theorem exp_integral_ne_zero_lem {η β a Δ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) {ψ : ℕ → ℝ}
    (h_ne_zero_hyp_1598 : ∀ k, 0 ≤ ψ k) (h_step_hyp_59594 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ}
    (hs : s ∈ IsConvexMeasureLePred52 η β a Δ) {T : ℝ} (hT : a + Δ ≤ T) :
    (∀ u, coreArithmeticDef_2130 η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β) ∧
      (∀ u, 0 ≤ coreArithmeticDef_2130 η ψ s u) ∧
      ∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η ψ s u ≤ η * sumDef_600 η β ψ ∧
      ∫ u in (0 : ℝ)..T, coreArithmeticDef_2130 η ψ s u * Real.exp (-u) ≤
        Real.exp (-((s : ℝ) * η)) * (η * sumDef_600 η β ψ) := by
  have hsupp : ∀ u, coreArithmeticDef_2130 η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β := by
    intro u hu
    unfold coreArithmeticDef_2130 at hu
    split_ifs at hu with h
    · refine ⟨h, ?_⟩
      have h_le_hyp_13948 : ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η ≤ β :=
        not_lt.1 fun h' => hu (h_step_hyp_59594 _ h')
      have h2 : (u - (s : ℝ) * η) / η < ⌊(u - (s : ℝ) * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at h2
      linarith
    · exact absurd rfl hu
  have hnn : ∀ u, 0 ≤ coreArithmeticDef_2130 η ψ s u := fun u => by
    unfold coreArithmeticDef_2130
    split_ifs
    · exact h_ne_zero_hyp_1598 _
    · exact le_rfl
  have abs_eq_lem_1044 : Measurable (coreArithmeticDef_2130 η ψ s) := by
    show Measurable fun u => if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_from_nat (f := ψ)).comp
        (Measurable.comp (Nat.measurable_floor (R := ℝ))
          ((measurable_id.sub_const _).div_const _))) measurable_const
  let G : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
    (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u
  have h_le_hyp_10348 : ∀ k : ℕ, Integrable
      ((Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k)) :=
    fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
  have h_step_hyp_31806 : Integrable G := integrable_finsetSum _ fun k _ => h_le_hyp_10348 k
  have h_mem_hyp_1506 : ∫ u, G u = η * sumDef_600 η β ψ := by
    rw [integral_finsetSum _ fun k _ => h_le_hyp_10348 k]
    simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    unfold sumDef_600
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_real_Ico_of_le (by nlinarith)]
    ring
  have hle := sum_le_lem_640 hη h_ne_zero_hyp_1598 h_step_hyp_59594 s
  refine ⟨hsupp, hnn, ?_, ?_⟩
  · rw [← h_mem_hyp_1506]
    exact integral_le_of_integrable_measurable_lem abs_eq_lem_1044.aestronglyMeasurable h_step_hyp_31806 hnn hle T
  · rw [← h_mem_hyp_1506, ← integral_const_mul]
    refine integral_le_of_integrable_measurable_lem (f := fun u => coreArithmeticDef_2130 η ψ s u * Real.exp (-u))
      (abs_eq_lem_1044.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
      (h_step_hyp_31806.const_mul _) (fun u => mul_nonneg (hnn u) (Real.exp_pos _).le) (fun u => ?_) T
    show coreArithmeticDef_2130 η ψ s u * Real.exp (-u) ≤ Real.exp (-((s : ℝ) * η)) * G u
    by_cases hc : coreArithmeticDef_2130 η ψ s u = 0
    · rw [hc, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => h_ne_zero_hyp_1598 k) _)
    calc coreArithmeticDef_2130 η ψ s u * Real.exp (-u) ≤ coreArithmeticDef_2130 η ψ s u * Real.exp (-((s : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hsupp u hc).1])) (hnn u)
      _ = Real.exp (-((s : ℝ) * η)) * coreArithmeticDef_2130 η ψ s u := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) * η)) * G u :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le

end ArtinDedekindLSeries.ConvexMeasureNs374
