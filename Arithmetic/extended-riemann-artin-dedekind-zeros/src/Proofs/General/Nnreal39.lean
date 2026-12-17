module
public import Proofs.Measure.MeasureExpLog14

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849

open aux_sym_10207.AuxNs200

def auxDef_8659 (η : ℝ) (r : ℕ) (k₀ : ℤ) : aux_sym_2427 := fun j k =>
  if (k₀ ≤ k ∧ k < logDef_79 η) ∧ j < r then 1 else 0

theorem aux_lem_19913 (η : ℝ) (r : ℕ) (k₀ : ℤ) : (auxDef_8659 η r k₀).AuxNs149 r k₀ (logDef_79 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · intro i j hij
    simp only [auxDef_8659]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (lt_of_le_of_lt hij h1.2) (by omega)
  · simp only [auxDef_8659]; split_ifs <;> simp
  · simp only [auxDef_8659]; split_ifs with h
    · omega
    · rfl
  · simp only [auxDef_8659] at hjk
    split_ifs at hjk with h
    · exact h.1
    · exact absurd rfl hjk

theorem aux_le_lem_8197 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hk : k₀ ≤ 0) (hr : 1 ≤ r) (hη : 0 < η)
    (x : aux_sym_4585 Φ β r) (j : ℕ) (k : ℤ) : auxDef_11121 (β := β) h η k₀ x j k ≤ auxDef_8659 η r k₀ j k := by
  have hρ : (0 : ℝ≥0) < (aux_sym_3513 β r : ℝ≥0) := by
    have : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast this
  set ω := AuxNs259.auxDef_13334 r η k₀ (x.1.2 : ℕ) with hω
  have aux_sym_5019 : ∀ i j k, r ≤ j → AuxNs259.aux_sym_165 r i j k = 0 := by
    intro i j k hj
    simp only [AuxNs259.aux_sym_165, Real.toNNReal_eq_zero, sub_nonpos]
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hom1 : ∀ i j k, AuxNs259.aux_sym_165 r i j k ≤ 1 := by
    intro i j k
    simp only [AuxNs259.aux_sym_165]
    rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  have h_step_39489 : ω j k ≤ 1 := by
    simp only [hω, AuxNs259.auxDef_13334]
    split_ifs
    · exact hom1 _ _ _
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  have h_step_2164 : (¬ (k₀ ≤ k ∧ k < logDef_79 η) ∨ r ≤ j) → ω j k = 0 := by
    intro hc
    simp only [hω, AuxNs259.auxDef_13334]
    split_ifs with h1 h2 h3
    · rcases hc with hc | hc
      · exact absurd ⟨hk.trans h1.1, h1.2⟩ hc
      · exact aux_sym_5019 _ _ _ hc
    · rcases hc with hc | hc
      · exact absurd ⟨h2.1, h2.2.trans_le (Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le))⟩ hc
      · omega
    · rfl
    · rfl
  simp only [auxDef_11121, AuxNs1422, auxDef_8659]
  split_ifs with hw
  · rw [div_le_one hρ]
    have hb : aux_sym_9583 h η β r k₀ ω j k ≤ 1 := by
      simp only [aux_sym_9583]; split_ifs
      · exact h_step_39489
      · exact le_rfl
      · exact zero_le_one
      · exact zero_le_one
    have hc : aux_sym_6792 h η β r k₀ ω j k ≤ 2 * r := by
      simp only [aux_sym_6792]; split_ifs
      · calc (r : ℝ≥0) * ω j k ≤ r * 1 := mul_le_mul_of_nonneg_left h_step_39489 (by positivity)
          _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) one_le_two
      · push_cast [Nat.cast_sub (by omega : j ≤ 2 * r)]
        exact tsub_le_self
      · exact bot_le
      · exact bot_le
    calc ((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * aux_sym_9583 h η β r k₀ ω j k + aux_sym_6792 h η β r k₀ ω j k
        ≤ ((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * 1 + 2 * r := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc
      _ ≤ (aux_sym_3513 β r : ℝ≥0) := by
        rw [mul_one]
        have : aux_sym_637 β r - (x.2 : ℕ) + 2 * r ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
        exact_mod_cast this
  · have h0 : ω j k = 0 := h_step_2164 (by by_contra hc; push Not at hc; exact hw ⟨hc.1, hc.2⟩)
    have hb : aux_sym_9583 h η β r k₀ ω j k = 0 := by
      simp only [aux_sym_9583]; split_ifs with h1 h2 h3 <;> first | exact h0 | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    have hc : aux_sym_6792 h η β r k₀ ω j k = 0 := by
      simp only [aux_sym_6792]; split_ifs with h1 h2 h3 <;> first | (rw [h0, mul_zero]) | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    rw [hb, hc, mul_zero, zero_add, zero_div]

end aux_sym_10207.AuxNs200.AuxNs6849
