module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureExpLog20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

def logDef_100 : Prop :=
  ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → h_step_38513 ≤ Real.log aux_sym_3342 →
    Real.log aux_sym_3342 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log q₁ ≤ z →
    ∃ Q₂ h_step_49424 Q₃ : ℕ, ∃ _ : NeZero Q₂, ∃ _ : NeZero h_step_49424, ∃ _ : NeZero Q₃,
      h * sc.T ^ 2 * Q ≤ Q₂ ∧ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_49424 ∧ (q₁ : ℝ) * sc.T ^ 10 ≤ h_step_49424 ∧
      (h_step_49424 : ℝ) * sc.T ^ 10 ≤ Q₃ ∧ h_step_38513 ≤ Real.log h_step_49424 ∧ Real.log h_step_49424 + 10 * Real.log sc.T ≤ US ∧
      Real.log Q₃ ≤ US ∧ Nonempty (∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc h_step_49424 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) ∧
      Nonempty (∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q₃ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η))

theorem aux_lem_10241 : logDef_100 := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ _ _ _ hN hR h_step_31429 hl₁ hl₂ h_step_10529
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one aux_sym_9572
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_7931 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num)
      (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT)
  clear hT
  have h_step_20223 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_29533 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num : 2 ≤ 2000)) hR.env.aux_sym_10381
  have h_step_54683 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
  have h_step_23650 : 1 ≤ h := le_trans h_step_54683 h_step_29533
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le zero_lt_one h_step_23650
  have h_step_32202 : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  set f : ℝ := 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 with h_step_21895
  have hf1 : 1 ≤ f :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _)]))
      h_step_53901
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_step_6628 : (1 : ℝ) ≤ aux_sym_3342 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne aux_sym_3342)
  have aux_sym_1386 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have h_step_3554 : Real.log q₁ + 10 * Real.log sc.T ≤ US - 30 * Real.log sc.T := by
    have h1 := hR.aux_sym_9825
    have h2 := hR.log_fld_14
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  set x₂ : ℝ := h * sc.T ^ 2 * Q with hx₂
  have h_step_15493 : 1 ≤ x₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_23650 h_step_54683) h_step_8187
  set Q₂ : ℕ := ⌈x₂⌉₊ with h_step_7258
  have h_step_48125 : x₂ ≤ Q₂ := Nat.le_ceil _
  have h_step_40246 : (Q₂ : ℝ) ≤ 2 * x₂ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_51227 : NeZero Q₂ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have h_step_11263 : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  set y : ℝ := max (max (f * Q₂) (q₁ * sc.T ^ 10)) aux_sym_3342 with hy
  have hy1 : 1 ≤ y := le_trans h_step_6628 (le_max_right _ _)
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set h_step_49424 : ℕ := ⌈y⌉₊ with h_step_31097
  have h_step_30053 : y ≤ h_step_49424 := Nat.le_ceil _
  have h_step_9668 : (h_step_49424 : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_52164 : NeZero h_step_49424 := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have h_step_46186 : (0 : ℝ) < h_step_49424 := lt_of_lt_of_le hy0 h_step_30053
  set x₃ : ℝ := (h_step_49424 : ℝ) * sc.T ^ 10 with hx₃
  have h_step_18897 : 1 ≤ x₃ := one_le_mul_of_one_le_of_one_le (by linarith) h_step_53901
  set Q₃ : ℕ := ⌈x₃⌉₊ with h_step_7198
  have h_step_34515 : x₃ ≤ Q₃ := Nat.le_ceil _
  have h_step_50475 : (Q₃ : ℝ) ≤ 2 * x₃ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_44653 : NeZero Q₃ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  set B : ℝ := US - 30 * Real.log sc.T + Real.log 2 with hB
  have aux_sym_2936 : y ≤ Real.exp B := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      have e1 : f * Q₂ ≤ 2 * h * sc.T ^ 2 * aux_sym_3342 := by
        calc f * Q₂ ≤ f * (2 * x₂) := mul_le_mul_of_nonneg_left h_step_40246 (by linarith)
          _ = 2 * h * sc.T ^ 2 * (f * Q) := by rw [hx₂]; ring
          _ ≤ 2 * h * sc.T ^ 2 * aux_sym_3342 := mul_le_mul_of_nonneg_left h_step_31429 (by positivity)
      have e2 : Real.log (2 * h * sc.T ^ 2 * aux_sym_3342) = Real.log 2 + Real.log h + 2 * Real.log sc.T + Real.log aux_sym_3342 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have aux_sym_7858 := Real.log_le_log (by positivity) e1
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
  have h_step_16264 : Real.log y ≤ B := (Real.log_le_iff_le_exp hy0).2 aux_sym_2936
  have h_step_42177 : Real.log h_step_49424 ≤ Real.log 2 + B := by
    have := Real.log_le_log h_step_46186 h_step_9668
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have h_step_25331 : Real.log Q₃ ≤ Real.log 2 + Real.log h_step_49424 + 10 * Real.log sc.T := by
    have := Real.log_le_log (by positivity) h_step_50475
    rw [Real.log_mul (by norm_num) (by positivity), hx₃, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
    push_cast at this
    linarith
  have h_step_29102 : (aux_sym_3342 : ℝ) ≤ h_step_49424 := le_trans (le_max_right _ _) h_step_30053
  have h_step_49474 : h_step_38513 ≤ Real.log h_step_49424 := hl₁.trans (Real.log_le_log (by positivity) h_step_29102)
  have h_step_34454 : Real.log h_step_49424 + 10 * Real.log sc.T ≤ US := by linarith
  have h_step_39248 : Real.log Q₃ ≤ US := by linarith
  have h_step_8309 : (h_step_49424 : ℝ) ≤ Q₃ := le_trans (le_mul_of_one_le_right (by positivity) h_step_53901) h_step_34515
  have h_step_52448 : h_step_38513 ≤ Real.log Q₃ := h_step_49474.trans (Real.log_le_log h_step_46186 h_step_8309)
  have h_step_18401 : ∀ x : aux_sym_4585 Φ β r, Nonempty (w.AuxNs3805 sc h_step_49424 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) := fun x =>
    (hR.aux_sym_8401 _ (aux_lem_5028 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 h_step_49424 h_step_49474 (by linarith)
  have h_step_3441 : ∀ x : aux_sym_4585 Φ β r, Nonempty (w.AuxNs3805 sc Q₃ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) := fun x =>
    (hR.aux_sym_8401 _ (aux_lem_5028 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₃ h_step_52448 h_step_39248
  refine ⟨Q₂, h_step_49424, Q₃, h_step_51227, h_step_52164, h_step_44653, h_step_48125, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_30053,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_30053, h_step_34515, h_step_49474, h_step_34454, h_step_39248,
    ⟨fun x => (h_step_18401 x).some⟩, ⟨fun x => (h_step_3441 x).some⟩⟩

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682
