module

public import Proofs.Measure.MeasureIntegralGalois2
public import Proofs.Measure.MeasureIntegrableIntegralEq66
public import Proofs.Measure.MeasureNumberFieldExpEq
public import Proofs.Measure.MeasurableMeasureIntegralEq46

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section AuxNs5457

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem measurable_lem_128 (P : aux_sym_2427) (h η : ℝ) (j : ℕ) : Measurable (aux_sym_2427.aux_sym_3831 P h η j) := by
  unfold aux_sym_2427.aux_sym_3831
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hg : Measurable fun μ : ℝ => Real.log (μ / h) / η :=
    (Real.measurable_log.comp (measurable_id.div_const h)).div_const η
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp (Int.measurable_ceil.comp hg)

theorem measurable_lem_66 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α j : ℕ) :
    Measurable (slice D Θ (auxDef_8707 (n := k) f h η r h β i) α j) := by
  have hc : Measurable (nnrealSumDef_2 (n := k) f h η β.1 j) := by
    have : nnrealSumDef_2 (n := k) f h η β.1 j = fun μ => ∑ k' : Fin k, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k'' => f β.1 k'' - k') h η j μ := by
      funext μ
      simp [nnrealSumDef_2, Finset.sum_apply]
    rw [this]
    exact Finset.measurable_sum _ fun k' _ => measurable_lem_128 _ _ _ _
  have hb : Measurable (aux_sym_9270 f h η β j) := measurable_lem_128 _ _ _ _
  have h_step_36023 : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i).toNNReal := by
    fun_prop
  have aux_sym_10077 : Measurable (auxDef_8707 (n := k) f h η r h β i j) := by
    show Measurable fun μ => nnrealSumDef_2 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * AuxNs829.aux_sym_7793 r i).toNNReal * aux_sym_9270 f h η β j μ
    exact hc.add (h_step_36023.mul hb)
  unfold slice
  exact measurable_const.min (measurable_real_toNNReal.comp
    (((measurable_const.mul (measurable_coe_nnreal_real.comp aux_sym_10077)).div_const Θ).sub_const _))

theorem le_of_nnreal_lem_179 (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : (slice D Θ a α j μ : ℝ) ≤ 1 := by
  unfold slice
  exact_mod_cast min_le_left _ _

theorem aux_le_lem_1674 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ : ℝ) ≤ 1 := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem exp_le_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ : 0 ≤ β₀) :
    (measureEnnrealDef p).real (Set.Ioc h (h * Real.exp β₀)) ≤ β₀ := by
  have hsub : Set.Ioc h (h * Real.exp β₀) ⊆ Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀) := by
    intro μ hμ
    have hμ0 : 0 < μ := hh.trans hμ.1
    refine ⟨Real.log_lt_log hh hμ.1, ?_⟩
    calc Real.log μ ≤ Real.log (h * Real.exp β₀) := Real.log_le_log hμ0 hμ.2
      _ = Real.log h + β₀ := by rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  have aux_sym_5060 : measureEnnrealDef p (Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀)) ≤ ENNReal.ofReal β₀ := by
    rw [← Measure.map_apply Real.measurable_log measurableSet_Ioc, aux_sym_4249.aux_sym_1256.AuxNs6342.measure_log_eq_lem (p := p)]
    calc (volume.restrict (Set.Ico 0 (0 + Real.log p))) (Set.Ioc (Real.log h) (Real.log h + β₀))
        ≤ volume (Set.Ioc (Real.log h) (Real.log h + β₀)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal β₀ := by rw [Real.volume_Ioc]; ring_nf
  have h1 : measureEnnrealDef p (Set.Ioc h (h * Real.exp β₀)) ≤ ENNReal.ofReal β₀ := (measure_mono hsub).trans aux_sym_5060
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hβ h1

theorem exp_le_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ₀ : β₀ ≤ 1 / 100) :
    (measureEnnrealDef p).real (Set.Ioc h (h * Real.exp β₀)) ≤ 1 / 100 := by
  rcases le_or_gt 0 β₀ with hβ | hβ
  · exact (exp_le_of_prime_lem_2 p hh hβ).trans hβ₀
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ < 1 := (Real.exp_lt_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    rw [hW]
    simp

theorem finset_sum_le_of_prime_lem_4 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_step_15859 : η ≤ 1 / D) (p n : ℕ) [Fact p.Prime] (aux_sym_11025 : k ≤ n) :
    ∑ α ∈ Finset.range D, aux_sym_9833.Cone.aux_sym_6029 p n (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α)
        (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η) ≤
      4 * k ∧
    ∀ α, auxDef_10122 β₀ η k (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n) := by
  refine ⟨?_, fun α => MeasureNumberFieldNs8.aux_lem_28088 f h_step_3053 hβ₀ hh hη hr hk β i hD h_step_15859 n aux_sym_11025 α⟩
  classical
  have h_step_41930 : MeasurableSet (aux_sym_4249.AuxNs4096.aux_decl_165 p) := by unfold aux_sym_4249.AuxNs4096.aux_decl_165; exact measurableSet_Ioo
  let F : ℕ → ℕ → ℝ → ℝ := fun α j μ =>
    ((aux_sym_9833.aux_sym_23 p ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j) μ : ℝ) -
      (aux_sym_9833.aux_sym_23 p (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j) μ : ℝ)) ^ 2
  have h_step_26491 : ∀ (g : ℝ → ℝ≥0) (μ : ℝ), (aux_sym_9833.aux_sym_23 p g μ : ℝ) = if μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p then (g μ : ℝ) else 0 := by
    intro g μ
    by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, Set.indicator, hμ]
  have aux_sym_2568 : ∀ α j μ, 0 ≤ F α j μ ∧ F α j μ ≤ 1 := by
    intro α j μ
    have ha := le_of_nnreal_lem_179 D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α j μ
    have hb := aux_le_lem_1674 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n) h η j μ
    have ha0 : (0 : ℝ) ≤ ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
    have aux_sym_989 : (0 : ℝ) ≤ (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) := NNReal.coe_nonneg _
    refine ⟨sq_nonneg _, ?_⟩
    simp only [F, h_step_26491]
    split_ifs <;> nlinarith
  have h_step_49713 : ∀ α j, Measurable (F α j) := by
    intro α j
    have h1 := ((measurable_lem_66 (h := h) (η := η) f β i D (64 * k) α j).indicator h_step_41930)
    have h2 := ((measurable_lem_128 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j).indicator h_step_41930)
    exact ((measurable_coe_nnreal_real.comp h1).sub (measurable_coe_nnreal_real.comp h2)).pow_const 2
  have h_step_20846 : ∀ α j, Integrable (F α j) (measureEnnrealDef p) := fun α j =>
    Integrable.mono' (integrable_const (1 : ℝ)) (h_step_49713 α j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (aux_sym_2568 α j μ).1]; exact (aux_sym_2568 α j μ).2)
  have aux_sym_2202 : ∀ j, j < n → ∀ μ, ∑ α ∈ Finset.range D, F α j μ ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
    intro j hj μ
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (MeasureNumberFieldNs8.exp_finset_le_lem_10 f h_step_3053 hβ₀ hh hη hr hk β i hD h_step_15859 n aux_sym_11025 hj μ)
    simp only [F, h_step_26491]
    split_ifs
    · exact le_rfl
    · simp only [sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hW := exp_le_of_prime_lem_3 (h := h) (β₀ := β₀) p hh hβ₀
  have h_step_47223 : ∀ j, j < n → ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂measureEnnrealDef p ≤
      (if j < k then 1 else 0) * (2 / 100) := by
    intro j hj
    have hg : (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0)) =
        if j < k then (Set.Ioc h (h * Real.exp β₀)).indicator (fun _ => (2 : ℝ)) else 0 := by
      funext μ
      by_cases hjk : j < k <;> by_cases hμ : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [hjk, hμ, Set.indicator]
    have h_step_13889 : Integrable (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0))
        (measureEnnrealDef p) := by
      rw [hg]
      split_ifs
      · exact (integrable_const (2 : ℝ)).indicator measurableSet_Ioc
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_finset_sum _ fun α _ => h_step_20846 α j) h_step_13889 (aux_sym_2202 j hj)).trans ?_
    rw [hg]
    split_ifs
    · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      nlinarith
    · simp
  calc ∑ α ∈ Finset.range D, aux_sym_9833.Cone.aux_sym_6029 p n (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α)
          (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η)
        = ∑ j ∈ Finset.range n, ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂measureEnnrealDef p := by
          simp only [aux_sym_9833.Cone.aux_sym_6029]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun α _ => h_step_20846 α j]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, (if j < k then 1 else 0) * (2 / 100 : ℝ) :=
          Finset.sum_le_sum fun j hj => h_step_47223 j (Finset.mem_range.1 hj)
      _ = ((Finset.range n).filter (· < k)).card * (2 / 100 : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
      _ ≤ k * (2 / 100 : ℝ) := by
          gcongr
          exact (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
      _ ≤ 4 * k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem exp_eq_lem_75 (hh : 0 < h) (t : ℝ) : (h * Real.exp β₀ - h) * (t * 2 / h) = t * (2 * (Real.exp β₀ - 1)) := by
  field_simp

theorem finset_sum_le_lem_113 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_step_15859 : η ≤ 1 / D) (n : ℕ) (aux_sym_11025 : k ≤ n) :
    ∑ α ∈ Finset.range D, aux_sym_2379 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h β₀ n ≤
      ∑ α ∈ Finset.range D,
        aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) η n 0
          (auxDef_7627 β₀ η) + 4 * k := by
  classical
  have h_step_9448 : ∀ α, 0 ≤ aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) η n 0 (auxDef_7627 β₀ η) := by
    intro α
    unfold aux_sym_2427.wt
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k' _ => mul_nonneg (NNReal.coe_nonneg _) ?_
    have : Real.exp (k' * η) ≤ Real.exp ((k' + 1) * η) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt β₀ 0 with hβ | hβ
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ ≤ 1 := (Real.exp_le_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    have h0 : ∀ α, aux_sym_2379 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h β₀ n = 0 := fun α => by simp [aux_sym_2379, hW]
    simp only [h0, Finset.sum_const_zero]
    have := Finset.sum_nonneg fun α (_ : α ∈ Finset.range D) => h_step_9448 α
    linarith
  have hst : ∀ α, aux_sym_2379 (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n =
      aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) η n 0 (auxDef_7627 β₀ η) := fun α =>
    aux_eq_lem_1047 _ hh hη hβ n fun j k' aux_sym_8036 => by
      refine (MeasureNumberFieldNs8.aux_lem_28088 f h_step_3053 hβ₀ hh hη hr hk β i hD h_step_15859 n aux_sym_11025 α).2 k' fun h0 => aux_sym_8036 ?_
      simp [aux_sym_2427.aux_decl_583, h0]
  simp only [← hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have aux_sym_7917 : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, (g μ : ℝ) ≤ 1) →
      Integrable (fun μ => (g μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := by
    intro g hg hg1
    refine Integrable.mono' (integrable_const (1 / h)) ((measurable_coe_nnreal_real.comp hg).div_const h).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hh.le)]
    exact div_le_div_of_nonneg_right (hg1 μ) hh.le
  have hia : ∀ α j, Integrable (fun μ => ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    aux_sym_7917 _ (measurable_lem_66 (h := h) (η := η) f β i D (64 * k) α j) (le_of_nnreal_lem_179 _ _ _ α j)
  have hib : ∀ α j, Integrable (fun μ => (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)
      (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    aux_sym_7917 _ (measurable_lem_128 _ h η j) (aux_le_lem_1674 _ h η j)
  have hvol : volume.real (Set.Ioc h (h * Real.exp β₀)) = h * Real.exp β₀ - h :=
    Real.volume_real_Ioc_of_le (le_mul_of_one_le_right hh.le (Real.one_le_exp hβ.le))
  have h_step_13812 : ∀ j, j < n → ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) / h) ≤
      (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
        (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
    intro j hjn
    have hc : Integrable (fun _ : ℝ => (if j < k then (1 : ℝ) else 0) * 2 / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) :=
      integrable_const _
    calc ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) / h)
        ≤ ∫ μ in Set.Ioc h (h * Real.exp β₀), ((∑ α ∈ Finset.range D,
            (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h) + (if j < k then (1 : ℝ) else 0) * 2 / h) := by
          refine integral_mono (integrable_finset_sum _ fun α _ => hia α j)
            ((integrable_finset_sum _ fun α _ => hib α j).add hc) fun μ => ?_
          have aux_sym_2202 := MeasureNumberFieldNs8.aux_lem_504 f h_step_3053 hβ₀ hh hη hr hk β i hD h_step_15859 n aux_sym_11025 hjn μ
          have hind : 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0) ≤ (if j < k then (1 : ℝ) else 0) * 2 := by
            by_cases h1 : j < k
            · by_cases h2 : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [h1, h2]
            · simp [h1]
          simp only [← Finset.sum_div]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
      _ = (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
            (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
            (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
          rw [integral_add (integrable_finset_sum _ fun α _ => hib α j) hc, setIntegral_const, hvol, smul_eq_mul]
          rw [exp_eq_lem_75 hh]
  have h_step_9279 : Real.exp β₀ ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp β₀ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have he1 : 1 ≤ Real.exp β₀ := Real.one_le_exp hβ.le
  calc ∑ α ∈ Finset.range D, aux_sym_2379 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h β₀ n
      = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) j μ : ℝ) / h) := by
        simp only [aux_sym_2379]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hia α j]
    _ ≤ ∑ j ∈ Finset.range n, ((∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
          (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
          (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1))) :=
        Finset.sum_le_sum fun j hj => h_step_13812 j (Finset.mem_range.1 hj)
    _ = ∑ α ∈ Finset.range D, aux_sym_2379 (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n +
          ((Finset.range n).filter (· < k)).card * (2 * (Real.exp β₀ - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        congr 1
        simp only [aux_sym_2379]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hib α j]
    _ ≤ ∑ α ∈ Finset.range D, aux_sym_2379 (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n + 4 * k := by
        have hcard : (((Finset.range n).filter (· < k)).card : ℝ) ≤ k := by
          exact_mod_cast (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
        have hc0 : (0 : ℝ) ≤ 2 * (Real.exp β₀ - 1) := by linarith
        have : (((Finset.range n).filter (· < k)).card : ℝ) * (2 * (Real.exp β₀ - 1)) ≤ k * 4 :=
          mul_le_mul hcard (by linarith) hc0 aux_sym_6142
        linarith

end AuxNs5457

end aux_sym_10207.AuxNs214
