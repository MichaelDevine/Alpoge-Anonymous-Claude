module
public import Proofs.Measure.MeasurableMeasurePrimeLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs4689

private theorem aux_le_lem_8143 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

private theorem exp_log_le_lem_57 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (μ / h) / η := ⟨_, rfl⟩
  rw [← ht]
  have hc : (((⌈t⌉ - 1 : ℤ)) : ℝ) = (⌈t⌉ : ℝ) - 1 := by push_cast; ring
  have hlt : (⌈t⌉ : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hle : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hpos : 0 < μ / h := div_pos hμ hh
  have aux_sym_4200 : Real.exp (t * η) = μ / h := by
    rw [ht, div_mul_cancel₀ _ hη.ne', Real.exp_log hpos]
  rw [hc]
  constructor
  · have h1 : Real.exp (((⌈t⌉ : ℝ) - 1) * η) < Real.exp (t * η) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hη)
    rw [aux_sym_4200, lt_div_iff₀ hh] at h1
    linarith
  · have h1 : Real.exp (t * η) ≤ Real.exp (((⌈t⌉ : ℝ) - 1 + 1) * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    rw [aux_sym_4200, div_le_iff₀ hh] at h1
    linarith

private theorem log_eq_zero_lem {h η μ : ℝ} {ω : aux_sym_2427} (hoff : ∀ j k, ¬ AuxNs259.expDef_75 η k → ω j k = 0)
    (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h)) (j : ℕ) :
    ω j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
  apply hoff
  rintro ⟨h1, h2⟩
  obtain ⟨t1, t2⟩ := exp_log_le_lem_57 hh hη hμ
  apply hout
  have a1 := mul_le_mul_of_nonneg_left h1 hh.le
  have a2 := mul_le_mul_of_nonneg_left h2 hh.le
  constructor <;> linarith

private theorem aux_eq_zero_lem_2160 {h β : ℝ} {r : ℕ} (l : ℕ) {m : ℝ} (hm : 0 < m) : auxDef_8924 h β r 0 0 l m = 0 := by
  unfold auxDef_8924
  have hz : max 0 (6 * min (aux_sym_9400 h * 0) m - 3 * aux_sym_9400 h * 0 - 2 * m) = (0 : ℝ) := by
    rw [mul_zero, min_eq_left hm.le]
    apply max_eq_left
    linarith
  rw [hz]
  simp

theorem nnreal_le_lem_65 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {Φ : Type} {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427}
    (hN : aux_sym_25 h η β r k₀) (hle : ∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k)
    (hoff : ∀ α j k, ¬ AuxNs259.expDef_75 η k → h_step_51540 α j k = 0) (α : Φ × Fin (r + 1)) (l : Fin (aux_sym_637 β r + 1))
    (j : ℕ) (μ : ℝ) :
    |((((3 : ℕ) : ℝ≥0) * Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))⁻¹ : ℝ≥0) *
        (nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) ((h_step_51540 α).aux_sym_3831 h η) (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 α j k) h η) l j μ : ℝ) -
      ((auxDef_6766 (β := β) h η h_step_51540 (α, l)).aux_sym_3831 h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have ha : 0 < aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have hρ : (0 : ℝ) ≤ (aux_sym_3513 β r : ℝ) := Nat.cast_nonneg _
  have h_step_36023 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * aux_sym_9400 h * aux_sym_3513 β r)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ha.le hρ)]
    push_cast
    ring
  rw [h_step_36023, inv_mul_eq_div]
  by_cases aux_sym_7472 : μ ∈ auxDef_1974 (aux_sym_9400 h) ∧ μ ≤ 3 * aux_sym_9400 h
  · exact nnreal_le_lem_38 hN (fun j k => (hle α j k).trans (aux_le_lem_8143 r η k₀ α.2 j k)) l j aux_sym_7472.1 aux_sym_7472.2
  have h_step_43460 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h) := by
    rintro ⟨h1, h2⟩
    apply aux_sym_7472
    refine ⟨?_, ?_⟩
    · show (0.76 : ℝ) * aux_sym_9400 h ≤ μ
      rw [h_step_43460, aux_sym_9400]
      linarith
    · rw [aux_sym_9400]
      linarith
  have hK : ((auxDef_6766 (β := β) h η h_step_51540 (α, l)).aux_sym_3831 h η j μ : ℝ) = 0 := by
    show ((auxDef_14038 h η β r (h_step_51540 α) (fun j k => (r : ℝ≥0) * h_step_51540 α j k) l).aux_sym_3831 h η j μ : ℝ) = 0
    unfold aux_sym_2427.aux_sym_3831
    split_ifs with hμ
    · have h0 := log_eq_zero_lem (hoff α) hh hη hμ hout j
      have hm : 0 < aux_sym_8062 h η (⌈Real.log (μ / h) / η⌉ - 1) := by unfold aux_sym_8062; positivity
      simp only [auxDef_14038, h0, mul_zero, NNReal.coe_zero]
      rw [aux_eq_zero_lem_2160 _ hm]
      simp
    · simp
  have hT : (nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) ((h_step_51540 α).aux_sym_3831 h η) (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 α j k) h η) l j μ : ℝ)
      = 0 := by
    by_cases hs : μ ∈ auxDef_1974 (aux_sym_9400 h)
    · have h_step_24515 : 3 * aux_sym_9400 h < μ := by
        by_contra hc
        exact aux_sym_7472 ⟨hs, not_lt.mp hc⟩
      have hμ : 0 < μ := by linarith
      have h0 : (h_step_51540 α).aux_sym_3831 h η j μ = 0 := by
        unfold aux_sym_2427.aux_sym_3831
        rw [if_pos hμ]
        exact log_eq_zero_lem (hoff α) hh hη hμ hout j
      have h_step_51736 : aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 α j k) h η j μ = 0 := by
        unfold aux_sym_2427.aux_sym_3831
        rw [if_pos hμ]
        simp only [log_eq_zero_lem (hoff α) hh hη hμ hout j, mul_zero]
      have hg : aux_sym_8122 (aux_sym_9400 h) ((h_step_51540 α).aux_sym_3831 h η) j μ = 0 := by
        unfold aux_sym_8122
        rw [h0, NNReal.coe_zero, mul_zero, min_eq_left hμ.le]
        apply max_eq_left
        linarith
      simp only [nnrealIndicatorDef_4, Set.indicator_of_mem hs]
      rw [NNReal.coe_eq_zero, Real.toNNReal_eq_zero, hg, h0, h_step_51736]
      simp
    · simp [nnrealIndicatorDef_4, Set.indicator, hs]
  rw [hT, hK, zero_div, sub_zero, abs_zero]
  linarith

end aux_sym_10207.AuxNs200.AuxNs1915
