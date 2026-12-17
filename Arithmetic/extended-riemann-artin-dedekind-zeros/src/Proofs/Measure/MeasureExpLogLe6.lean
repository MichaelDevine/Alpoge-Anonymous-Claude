module

public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureExpNs12

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_3076 {sc : AuxStruct286} (hT : auxDef_12108 sc) : 2 ≤ sc.T := by
  have h : (10 : ℝ) ≤ 10 ^ 5000 := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : (10 : ℝ) ^ 5000 ≤ sc.T := by unfold auxDef_12108 at hT; exact hT.1
  exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (h.trans h1)

theorem aux_le_lem_830 {a b c : ℝ} (ha : 1 ≤ a) (hc : 2 ≤ c) (h : a * c ≤ b) : a ≤ ⌊b⌋₊ := by
  have h1 := Nat.sub_one_lt_floor b
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ a)
  linarith

theorem aux_lem_27612 {sc : AuxStruct286} (hT : auxDef_12108 sc) :
    ∃ K : ℕ, 0 < K ∧ sc.T ^ 10 ≤ (K : ℝ) ∧ Real.log K ≤ 11 * Real.log sc.T := by
  have aux_sym_10464 := aux_le_lem_3076 hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_53901 : 1 ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have hpos : 0 < ⌈sc.T ^ 10⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨⌈sc.T ^ 10⌉₊, hpos, Nat.le_ceil _, ?_⟩
  have hK : (⌈sc.T ^ 10⌉₊ : ℝ) ≤ sc.T ^ 11 := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    have h2 : sc.T ^ 11 = sc.T ^ 10 * sc.T := by ring
    have h3 := mul_le_mul_of_nonneg_left aux_sym_10464 (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    linarith
  have hK0 : (0 : ℝ) < ⌈sc.T ^ 10⌉₊ := by exact_mod_cast hpos
  calc Real.log ⌈sc.T ^ 10⌉₊ ≤ Real.log (sc.T ^ 11) := Real.log_le_log hK0 hK
    _ = 11 * Real.log sc.T := by rw [Real.log_pow]; push_cast; ring

theorem log_le_lem_53 {sc : AuxStruct286} (hT : auxDef_12108 sc) {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {lo U : ℝ} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (aux_sym_3604 : σ ⊕ σ → ℕ) [∀ s, NeZero (aux_sym_3604 s)]
    (h_step_40429 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 10 ≤ aux_sym_3604 s)
    (h_step_56044 : ∀ s, lo ≤ Real.log (aux_sym_3604 s) ∧ Real.log (aux_sym_3604 s) ≤ U - 10 * Real.log sc.T) :
    ∃ Q₀ Q' : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q' α) ∧ ∀ α,
      (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U ∧
      (q α : ℝ) * sc.T ^ 10 ≤ Q' α ∧ lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U ∧
      (Q' α : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧ (aux_sym_3604 (Sum.inl α) : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧
      (aux_sym_3604 (Sum.inr α) : ℝ) * sc.T ^ 4 ≤ Q' α := by
  have aux_sym_10464 := aux_le_lem_3076 hT
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_5406 : ∀ k : ℕ, 1 ≤ k → 2 ≤ sc.T ^ k := fun k hk =>
    aux_sym_10464.trans ((pow_one sc.T).symm.le.trans (pow_le_pow_right₀ aux_sym_9572 hk))
  have h_step_54353 : 0 < Real.exp U := Real.exp_pos U
  have aux_sym_8951 : 0 < sc.T ^ 5 := pow_pos aux_sym_4786 5
  have hY : Real.exp U / sc.T ^ 5 * sc.T ^ 5 = Real.exp U := div_mul_cancel₀ _ aux_sym_8951.ne'
  have h_step_33655 : 0 ≤ Real.exp U / sc.T ^ 5 := div_nonneg h_step_54353.le aux_sym_8951.le
  have h_step_28574 : ∀ s, (1 : ℝ) ≤ aux_sym_3604 s := fun s => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_14133 : ∀ s, (aux_sym_3604 s : ℝ) * sc.T ^ 10 ≤ Real.exp U := fun s => by
    have h0 : (0 : ℝ) < aux_sym_3604 s := by linarith [h_step_28574 s]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos aux_sym_4786 10)), Real.log_mul h0.ne' (pow_pos aux_sym_4786 10).ne',
      Real.log_pow]
    push_cast
    linarith [(h_step_56044 s).2]
  have hqX : ∀ α, (q α : ℝ) * sc.T ^ 30 ≤ Real.exp U := fun α => by
    have h0 : (0 : ℝ) < q α := by linarith [aux_sym_1386 α]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos aux_sym_4786 30)), Real.log_mul h0.ne' (pow_pos aux_sym_4786 30).ne',
      Real.log_pow]
    push_cast
    linarith [h_step_51167 α]
  have h_step_42276 : ∀ s, (aux_sym_3604 s : ℝ) * sc.T ^ 5 ≤ Real.exp U / sc.T ^ 5 := fun s => by
    refine le_of_mul_le_mul_right ?_ aux_sym_8951
    rw [hY]
    calc (aux_sym_3604 s : ℝ) * sc.T ^ 5 * sc.T ^ 5 = aux_sym_3604 s * sc.T ^ 10 := by ring
      _ ≤ _ := h_step_14133 s
  have h_step_9267 : ∀ α, (q α : ℝ) * sc.T ^ 25 ≤ Real.exp U / sc.T ^ 5 := fun α => by
    refine le_of_mul_le_mul_right ?_ aux_sym_8951
    rw [hY]
    calc (q α : ℝ) * sc.T ^ 25 * sc.T ^ 5 = q α * sc.T ^ 30 := by ring
      _ ≤ _ := hqX α
  have h_step_38262 : ∀ α, (1 : ℝ) ≤ q α * sc.T ^ 10 := fun α => one_le_mul_of_one_le_of_one_le (aux_sym_1386 α) (one_le_pow₀ aux_sym_9572)
  have h_step_55630 : ∀ s, (1 : ℝ) ≤ aux_sym_3604 s * sc.T ^ 4 := fun s => one_le_mul_of_one_le_of_one_le (h_step_28574 s) (one_le_pow₀ aux_sym_9572)
  have hA : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U⌋₊ := fun α =>
    aux_le_lem_830 (h_step_38262 α) (aux_sym_5406 20 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 20 = q α * sc.T ^ 30 := by ring
            _ ≤ _ := hqX α)
  have hD : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun α =>
    aux_le_lem_830 (h_step_38262 α) (aux_sym_5406 15 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 15 = q α * sc.T ^ 25 := by ring
            _ ≤ _ := h_step_9267 α)
  have h_step_12133 : ∀ s, (aux_sym_3604 s : ℝ) ≤ ⌊Real.exp U⌋₊ := fun s =>
    aux_le_lem_830 (h_step_28574 s) (aux_sym_5406 10 (by norm_num)) (h_step_14133 s)
  have h_step_53018 : ∀ s, (aux_sym_3604 s : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun s =>
    aux_le_lem_830 (h_step_28574 s) (aux_sym_5406 5 (by norm_num)) (h_step_42276 s)
  refine ⟨fun _ => ⌊Real.exp U⌋₊, fun _ => ⌊Real.exp U / sc.T ^ 5⌋₊, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U⌋₊ by linarith [hA α, h_step_38262 α])
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U / sc.T ^ 5⌋₊ by linarith [hD α, h_step_38262 α])
  have hX1 : (0 : ℝ) < ⌊Real.exp U⌋₊ := by linarith [hA α, h_step_38262 α]
  have h_step_40752 : (1 : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := by linarith [hD α, h_step_38262 α]
  have h_step_36684 : Real.exp U / sc.T ^ 5 ≤ Real.exp U := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 5) h_step_33655
    linarith
  have h_step_19400 : Real.log ⌊Real.exp U⌋₊ ≤ U :=
    (Real.log_le_log hX1 (Nat.floor_le h_step_54353.le)).trans_eq (Real.log_exp U)
  have h_step_8188 : Real.log ⌊Real.exp U / sc.T ^ 5⌋₊ ≤ U :=
    (Real.log_le_log (by linarith) ((Nat.floor_le h_step_33655).trans h_step_36684)).trans_eq (Real.log_exp U)
  refine ⟨hA α, (h_step_56044 _).1.trans (Real.log_le_log (by linarith [h_step_28574 (Sum.inl α)]) (h_step_12133 _)), h_step_19400, hD α,
    (h_step_56044 _).1.trans (Real.log_le_log (by linarith [h_step_28574 (Sum.inl α)]) (h_step_53018 _)), h_step_8188, ?_, ?_, ?_⟩
  · refine aux_le_lem_830 (one_le_mul_of_one_le_of_one_le h_step_40752 (one_le_pow₀ aux_sym_9572)) aux_sym_10464 ?_
    calc (⌊Real.exp U / sc.T ^ 5⌋₊ : ℝ) * sc.T ^ 4 * sc.T = ⌊Real.exp U / sc.T ^ 5⌋₊ * sc.T ^ 5 := by ring
      _ ≤ Real.exp U / sc.T ^ 5 * sc.T ^ 5 := mul_le_mul_of_nonneg_right (Nat.floor_le h_step_33655) aux_sym_8951.le
      _ = Real.exp U := hY
  · refine aux_le_lem_830 (h_step_55630 _) (aux_sym_5406 6 (by norm_num)) ?_
    calc (aux_sym_3604 (Sum.inl α) : ℝ) * sc.T ^ 4 * sc.T ^ 6 = aux_sym_3604 (Sum.inl α) * sc.T ^ 10 := by ring
      _ ≤ _ := h_step_14133 _
  · refine aux_le_lem_830 (h_step_55630 _) aux_sym_10464 ?_
    calc (aux_sym_3604 (Sum.inr α) : ℝ) * sc.T ^ 4 * sc.T = aux_sym_3604 (Sum.inr α) * sc.T ^ 5 := by ring
      _ ≤ _ := h_step_42276 _

end aux_sym_10207.aux_sym_7357.MeasureExpNs12
