module

public import Proofs.Measure.MeasureIntegralComplex21
public import Proofs.Measure.MeasurableMeasureExp11
public import Proofs.Measure.MeasureExpFinsetLe
public import Proofs.Measure.MeasureExpEnnrealLe
public import Proofs.Measure.MeasurableMeasureIntegralLe41
public import Proofs.Finset.ExpFinsetCardLe4
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

theorem measurable_integral_eq_zero_lem {η β a Δ : ℝ} (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_16345 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_step_43690 : ∀ k, 0 ≤ ψ k)
    (h_step_52740 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (expSumDef_5 η β a Δ ψ) ∧
      (∀ u, 0 ≤ expSumDef_5 η β a Δ ψ u ∧ expSumDef_5 η β a Δ ψ u ≤ finsetSumDef_143 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → expSumDef_5 η β a Δ ψ u = 0) ∧
      (∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
        (1 - β) * finsetSumDef_143 η β ψ ≤ expSumDef_5 η β a Δ ψ u) ∧
      eVariationOn (expSumDef_5 η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * finsetSumDef_143 η β ψ) ∧
      finsetSumDef_143 η β ψ * Δ / 8 ≤ ∫ u in a..a + Δ, expSumDef_5 η β a Δ ψ u ∧
      ∫ u in a..a + Δ, |expSumDef_5 η β a Δ ψ u - (∫ v in a..a + Δ, expSumDef_5 η β a Δ ψ v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, expSumDef_5 η β a Δ ψ v ∧
      ∑ s ∈ finsetDef_172 η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  obtain ⟨hm, hb, hsupp⟩ := AuxNs911.measurable_eq_zero_lem_2 hη h_step_18742 h_step_16345 hΔ ha h_step_43690 h_step_52740
  have aux_sym_8976 : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
      (1 - β) * finsetSumDef_143 η β ψ ≤ expSumDef_5 η β a Δ ψ u := fun u h1 h2 =>
    AuxNs911.aux_le_lem_6240 hη h_step_18742 h_step_16345 hΔ ha h_step_43690 h_step_52740 u h1 h2
  obtain ⟨m1, aux_sym_1112⟩ := AuxNs911.integral_le_of_measurable_lem hη h_step_18742 h_step_16345 hΔ hm (fun u => (hb u).1)
    (fun u => (hb u).2) aux_sym_8976
  exact ⟨hm, hb, hsupp, aux_sym_8976, AuxNs911.ennreal_le_lem_22 hη h_step_18742 h_step_16345 hΔ ha h_step_43690 h_step_52740, m1, aux_sym_1112,
    AuxNs911.exp_sum_le_lem_4 hη h_step_18742 h_step_16345 ha⟩

theorem integral_le_of_measurable_measure_lem_2 {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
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

theorem finset_indicator_le_lem_2 {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} (h_step_43690 : ∀ k, 0 ≤ ψ k)
    (h_step_52740 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (s : ℕ) (u : ℝ) :
    aux_sym_7892 η ψ s u ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u := by
  have hG : 0 ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u :=
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => h_step_43690 k) _
  unfold aux_sym_7892
  split_ifs with hu
  · set j := ⌊(u - (s : ℝ) * η) / η⌋₊ with hj
    by_cases h_step_13552 : ψ j = 0
    · rw [h_step_13552]; exact hG
    have h_step_50494 : ((j : ℝ) + 1) * η ≤ β := not_lt.1 fun h => h_step_13552 (h_step_52740 j h)
    have hq : 0 ≤ (u - (s : ℝ) * η) / η := div_nonneg (by linarith) hη.le
    have h_step_29609 : j ∈ Finset.range (⌊β / η⌋₊ + 1) := by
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
          (fun k _ => Set.indicator_nonneg (fun _ _ => h_step_43690 k) _) h_step_29609
  · exact hG

theorem integral_exp_ne_zero_lem {η β a Δ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) {ψ : ℕ → ℝ}
    (h_step_43690 : ∀ k, 0 ≤ ψ k) (h_step_52740 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ}
    (hs : s ∈ finsetDef_172 η β a Δ) {T : ℝ} (hT : a + Δ ≤ T) :
    (∀ u, aux_sym_7892 η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β) ∧
      (∀ u, 0 ≤ aux_sym_7892 η ψ s u) ∧
      ∫ u in (0 : ℝ)..T, aux_sym_7892 η ψ s u ≤ η * finsetSumDef_143 η β ψ ∧
      ∫ u in (0 : ℝ)..T, aux_sym_7892 η ψ s u * Real.exp (-u) ≤
        Real.exp (-((s : ℝ) * η)) * (η * finsetSumDef_143 η β ψ) := by
  have hsupp : ∀ u, aux_sym_7892 η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β := by
    intro u hu
    unfold aux_sym_7892 at hu
    split_ifs at hu with h
    · refine ⟨h, ?_⟩
      have h_step_50494 : ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η ≤ β :=
        not_lt.1 fun h' => hu (h_step_52740 _ h')
      have h2 : (u - (s : ℝ) * η) / η < ⌊(u - (s : ℝ) * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at h2
      linarith
    · exact absurd rfl hu
  have hnn : ∀ u, 0 ≤ aux_sym_7892 η ψ s u := fun u => by
    unfold aux_sym_7892
    split_ifs
    · exact h_step_43690 _
    · exact le_rfl
  have aux_sym_7610 : Measurable (aux_sym_7892 η ψ s) := by
    show Measurable fun u => if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_from_nat (f := ψ)).comp
        (Measurable.comp (Nat.measurable_floor (R := ℝ))
          ((measurable_id.sub_const _).div_const _))) measurable_const
  let G : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
    (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u
  have h_step_36882 : ∀ k : ℕ, Integrable
      ((Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k)) :=
    fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
  have h_step_28050 : Integrable G := integrable_finsetSum _ fun k _ => h_step_36882 k
  have h_step_18528 : ∫ u, G u = η * finsetSumDef_143 η β ψ := by
    rw [integral_finsetSum _ fun k _ => h_step_36882 k]
    simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    unfold finsetSumDef_143
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_real_Ico_of_le (by nlinarith)]
    ring
  have hle := finset_indicator_le_lem_2 hη h_step_43690 h_step_52740 s
  refine ⟨hsupp, hnn, ?_, ?_⟩
  · rw [← h_step_18528]
    exact integral_le_of_measurable_measure_lem_2 aux_sym_7610.aestronglyMeasurable h_step_28050 hnn hle T
  · rw [← h_step_18528, ← integral_const_mul]
    refine integral_le_of_measurable_measure_lem_2 (f := fun u => aux_sym_7892 η ψ s u * Real.exp (-u))
      (aux_sym_7610.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
      (h_step_28050.const_mul _) (fun u => mul_nonneg (hnn u) (Real.exp_pos _).le) (fun u => ?_) T
    show aux_sym_7892 η ψ s u * Real.exp (-u) ≤ Real.exp (-((s : ℝ) * η)) * G u
    by_cases hc : aux_sym_7892 η ψ s u = 0
    · rw [hc, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => h_step_43690 k) _)
    calc aux_sym_7892 η ψ s u * Real.exp (-u) ≤ aux_sym_7892 η ψ s u * Real.exp (-((s : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hsupp u hc).1])) (hnn u)
      _ = Real.exp (-((s : ℝ) * η)) * aux_sym_7892 η ψ s u := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) * η)) * G u :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le

end aux_sym_10207.AuxNs1330
