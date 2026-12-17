module

public import Proofs.Measure.MeasureIntegralGalois2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureNumberFieldNs4

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs214

def auxDef_12773 (h η μ : ℝ) : ℤ := ⌈Real.log (μ / h) / η⌉ - 1

theorem exp_le_lem_92 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (auxDef_12773 h η μ * η) < μ ∧ μ ≤ h * Real.exp ((auxDef_12773 h η μ + 1) * η) := by
  have hc1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have aux_sym_514 := Int.le_ceil (Real.log (μ / h) / η)
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  unfold auxDef_12773
  push_cast
  constructor
  · have h1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
      have := (lt_div_iff₀ hη).1 (by linarith : (⌈Real.log (μ / h) / η⌉ : ℝ) - 1 < Real.log (μ / h) / η)
      linarith
    have h2 := (Real.lt_log_iff_exp_lt h_step_27654).1 h1
    rw [lt_div_iff₀ hh] at h2
    linarith
  · have h1 : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
      have := (div_le_iff₀ hη).1 aux_sym_514
      linarith
    have h2 := (Real.log_le_iff_le_exp h_step_27654).1 h1
    rw [div_le_iff₀ hh] at h2
    linarith

theorem aux_eq_lem_11264 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {K : ℤ} (h1 : h * Real.exp (K * η) < μ)
    (h2 : μ ≤ h * Real.exp ((K + 1) * η)) : auxDef_12773 h η μ = K := by
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  have l1 : (K : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt h_step_27654, lt_div_iff₀ hh]
    linarith
  have aux_sym_1247 : Real.log (μ / h) ≤ ((K : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp h_step_27654, div_le_iff₀ hh]
    linarith
  unfold auxDef_12773
  have : ⌈Real.log (μ / h) / η⌉ = K + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rw [lt_div_iff₀ hη]; linarith
    · rw [div_le_iff₀ hη]; linarith
  rw [this]
  ring

theorem aux_eq_lem_3529 {P : aux_sym_2427} {h η μ : ℝ} {j : ℕ} (hμ : 0 < μ) : aux_sym_2427.aux_sym_3831 P h η j μ = P j (auxDef_12773 h η μ) := by
  simp [aux_sym_2427.aux_sym_3831, hμ, auxDef_12773]

theorem exp_iff_of_nnreal_lem (g : ℕ → ℝ → ℝ≥0) (hanti : ∀ j' j μ, j' ≤ j → g j μ ≤ g j' μ) (hle : ∀ j μ, g j μ ≤ 1)
    {h η : ℝ} {m j : ℕ} (hj : j < m) (K : ℤ) :
    j < expNnrealFinsetDef_2 g h η m K ↔ ∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j μ = 1 := by
  classical
  have h_step_7145 : ∀ j' j'', j' ≤ j'' → (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) →
      ∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j' μ = 1 := by
    intro j' j'' h_step_34372 hP μ h1 h2
    exact le_antisymm (hle j' μ) ((hP μ h1 h2).symm.le.trans (hanti j' j'' μ h_step_34372))
  unfold expNnrealFinsetDef_2
  constructor
  · intro hlt
    by_contra hP
    have hsub : ((Finset.range m).filter fun j'' =>
        ∀ μ : ℝ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) ⊆ Finset.range j := by
      intro j'' h_step_6263
      simp only [Finset.mem_filter, Finset.mem_range] at h_step_6263 ⊢
      by_contra aux_sym_1561
      exact hP (h_step_7145 j j'' (not_lt.1 aux_sym_1561) h_step_6263.2)
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_range j)
    omega
  · intro hP
    have hsub : Finset.range (j + 1) ⊆ ((Finset.range m).filter fun j'' =>
        ∀ μ : ℝ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_range] at hj' ⊢
      exact ⟨by omega, h_step_7145 j' j (by omega) hP⟩
    have := (Finset.card_range (j + 1)).symm.le.trans (Finset.card_le_card hsub)
    omega

theorem finset_card_le_lem_72 (x : ℝ) (D : ℕ) :
    ((Finset.range D).filter fun α : ℕ => (α : ℝ) < x ∧ x < α + 2).card ≤ 2 := by
  classical
  have hsub : ((Finset.range D).filter fun α : ℕ => (α : ℝ) < x ∧ x < α + 2) ⊆ Finset.Ico (⌈x⌉₊ - 2) ⌈x⌉₊ := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hα ⊢
    have h1 : α < ⌈x⌉₊ := Nat.lt_ceil.2 hα.2.1
    have h2 : ⌈x⌉₊ ≤ α + 2 := Nat.ceil_le.2 (by push_cast; exact hα.2.2.le)
    omega
  calc _ ≤ (Finset.Ico (⌈x⌉₊ - 2) ⌈x⌉₊).card := Finset.card_le_card hsub
    _ = ⌈x⌉₊ - (⌈x⌉₊ - 2) := Nat.card_Ico _ _
    _ ≤ 2 := by omega

theorem aux_le_lem_6856 {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) {a : ℕ → ℝ → ℝ≥0} {j' j : ℕ} {μ : ℝ} (α : ℕ)
    (h : a j μ ≤ a j' μ) : slice D Θ a α j μ ≤ slice D Θ a α j' μ := by
  unfold slice
  refine min_le_min le_rfl (Real.toNNReal_le_toNNReal ?_)
  have : (a j μ : ℝ) ≤ a j' μ := by exact_mod_cast h
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left this hD
  have := div_le_div_of_nonneg_right this hΘ.le
  linarith

end aux_sym_10207.AuxNs214.MeasureNumberFieldNs4
