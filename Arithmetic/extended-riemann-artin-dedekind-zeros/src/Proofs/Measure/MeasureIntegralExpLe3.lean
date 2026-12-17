module
public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableMeasureExp13
public import Proofs.Measure.MeasureExpLogLe21
public import Proofs.Measure.MeasureLogNnrealLe8
public import Proofs.Measure.MeasureLogNnrealLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_le_lem_110 : ∀ c' : ℕ, ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50), 1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η M →
    100 ≤ z → z ≤ h_step_41925 → sc.n * Real.log sc.Y ≤ z → aux_sym_10207.aux_sym_7899 c' sc (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η)) Θ z :=
  AuxNs4988.aux_sym_4228

theorem log_card_le_lem_122 : ∀ c' : ℕ, ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → aux_sym_2427} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50), 1 ≤ x → AuxNs3481 ce c c' B x h_step_41925 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, aux_sym_10207.Frame c' sc (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η)) Θ z N (aux_sym_9581 h η P) (fun α => 2 ^ e α) Ω :=
  AuxNs4988.aux_sym_288

theorem log_le_lem_298 (hH : expNnrealDef_4) : ∀ c' : ℕ, ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ}
    {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → aux_sym_2427} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) → z ≤ h_step_41925 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.AuxNs3805 sc Q (aux_sym_9581 h η P α)) :=
  AuxNs4988.aux_sym_7269 hH

theorem aux_eq_lem_3592 {h η : ℝ} {P : aux_sym_2427} {m n : ℕ} (hh : 0 < h) (hη : 0 < η) (hm : m ≤ n)
    (hP : P.AuxNs149 m 0 (AuxNs5455.logDef_54 η)) : aux_sym_10207.integralNnrealFinsetDef_5 n (P.aux_sym_3831 h η) = h * P.wt η m 0 (AuxNs5455.logDef_54 η) := by
  classical
  obtain ⟨-, -, aux_sym_6647, hsupp⟩ := hP
  have h_step_41141 : ∀ μ : ℝ, 0 < μ → ∀ k : ℤ,
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ ⌈Real.log (μ / h) / η⌉ - 1 = k := by
    intro μ hμ k
    have h_step_27654 : 0 < μ / h := div_pos hμ hh
    rw [Set.mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff]
    have e1 : h * Real.exp (k * η) < μ ↔ (k : ℝ) < Real.log (μ / h) / η := by
      rw [lt_div_iff₀ hη, Real.lt_log_iff_exp_lt h_step_27654, lt_div_iff₀ hh, mul_comm h]
    have e2 : μ ≤ h * Real.exp ((k + 1) * η) ↔ Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hη, Real.log_le_iff_le_exp h_step_27654, div_le_iff₀ hh, mul_comm h]
    rw [e1, e2]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
  have aux_sym_2202 : ∀ j, Set.EqOn (fun μ => ((P.aux_sym_3831 h η j μ : ℝ≥0) : ℝ))
      (fun μ => ∑ k ∈ Finset.Ico 0 (AuxNs5455.logDef_54 η),
        (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ)
      (Set.Ioi 0) := by
    intro j μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply, h_step_41141 μ hμ']
    rw [Finset.sum_ite_eq]
    simp only [aux_sym_2427.aux_sym_3831, if_pos hμ']
    split_ifs with hk
    · rfl
    · have h0 : P j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
        by_contra aux_sym_8036
        exact hk (Finset.mem_Ico.mpr (hsupp j _ aux_sym_8036))
      simp [h0]
  have h_step_24235 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), ((P.aux_sym_3831 h η j μ : ℝ≥0) : ℝ) =
      h * ∑ k ∈ Finset.Ico 0 (AuxNs5455.logDef_54 η), (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioi (aux_sym_2202 j), integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ⊆ Set.Ioi 0 :=
        fun x hx => lt_trans (mul_pos hh (Real.exp_pos _)) hx.1
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      ring
    · intro k _
      exact ((integrableOn_const (μ := MeasureTheory.volume) measure_Ioc_lt_top.ne).integrable_indicator
        measurableSet_Ioc).integrableOn
  unfold aux_sym_10207.integralNnrealFinsetDef_5 aux_sym_2427.wt
  simp_rw [h_step_24235]
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => ?_), add_zero]
  have h_step_13601 : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hz : ∀ k, P j k = 0 := fun k => aux_sym_6647 j k h_step_13601
  simp [hz]

end aux_sym_10207.AuxNs200.AuxNs1625
