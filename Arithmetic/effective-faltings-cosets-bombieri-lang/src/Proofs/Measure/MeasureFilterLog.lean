module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_10343
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def aux_sym_297 (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (aux_sym_297 fun ω => Y ω = a)
def auxDef_8574 (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section aux_sym_6476

private theorem aux_le_lem_3916 (p : Ω → Prop) : 0 ≤ aux_sym_297 p := by
  unfold aux_sym_297; positivity

private theorem aux_le_lem_3747 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : aux_sym_297 p ≤ aux_sym_297 q := by
  classical
  unfold aux_sym_297
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem aux_le_lem_1744 (p : Ω → Prop) : aux_sym_297 p ≤ 1 := by
  unfold aux_sym_297
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem card_lt_lem_8 (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem aux_lt_lem_964 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < aux_sym_297 p := by
  unfold aux_sym_297
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (card_lt_lem_8 ω)
  simpa using h

private theorem aux_lt_lem_1348 (Y : Ω → α) (ω : Ω) : 0 < aux_sym_297 fun ω' => Y ω' = Y ω :=
  aux_lt_lem_964 (ω := ω) rfl

private theorem aux_eq_lem_2736 [Nonempty Ω] (p : Ω → Prop) : aux_sym_297 (fun ω => ¬ p ω) = 1 - aux_sym_297 p := by
  classical
  have hN := (card_lt_lem_8 (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold aux_sym_297
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem sum_eq_of_finset_lem_43 (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, aux_sym_297 (fun ω => Y ω = a ∧ p ω) = aux_sym_297 p := by
  classical
  unfold aux_sym_297
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem sum_le_of_finset_lem_95 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, aux_sym_297 (fun ω => Y ω = a) ≤ 1 := by
  have h := sum_eq_of_finset_lem_43 Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ aux_le_lem_1744 _

private theorem aux_eq_lem_10868 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, aux_sym_297 (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, aux_sym_297, div_mul_eq_mul_div]

private theorem card_sum_eq_lem_16 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = aux_sym_297 p * x + aux_sym_297 (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, aux_sym_297, aux_sym_297,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem aux_eq_lem_12277 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (card_lt_lem_8 (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem aux_le_lem_1525 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem log_card_eq_lem_3 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (aux_sym_297 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [aux_eq_lem_10868 Y (fun a => -Real.log (aux_sym_297 fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem aux_eq_zero_lem_1181 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [log_card_eq_lem_3]

private theorem aux_eq_zero_lem_158 [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : auxDef_8574 Y Z = 0 := by
  simp [auxDef_8574, aux_eq_zero_lem_1181]

private theorem aux_le_lem_9674 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [log_card_eq_lem_3, log_card_eq_lem_3]
  exact aux_le_lem_1525 fun ω => neg_le_neg (Real.log_le_log (aux_lt_lem_1348 Z ω) (aux_le_lem_3747 fun ω' => h ω' ω))

private theorem aux_sym_848 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with h_step_54887 | h_step_54887
  · simp [aux_eq_zero_lem_1181]
  have aux_sym_2202 : ∀ ω, -Real.log (aux_sym_297 fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (aux_sym_297 fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (aux_lt_lem_1348 Y ω))
    rw [Real.log_div (hq ω).ne' (aux_lt_lem_1348 Y ω).ne'] at h
    linarith
  have h_step_28292 : (∑ ω, q (Y ω) / aux_sym_297 fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [aux_eq_lem_10868 Y (fun a => q a / aux_sym_297 fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := aux_le_lem_1525 aux_sym_2202
  rw [← log_card_eq_lem_3, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, aux_eq_lem_12277] at h
  linarith

private theorem log_card_le_of_finset_lem_23 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    auxDef_8574 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have aux_sym_5944 : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := aux_sym_848 (fun ω => (Y ω, Z ω)) (fun x => aux_sym_297 (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (aux_lt_lem_1348 Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨aux_sym_5944 ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (aux_le_lem_3916 _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_le_of_finset_lem_95 Z aux_sym_5944)
      change ∑ a ∈ s b, aux_sym_297 (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (aux_le_lem_3916 _) (h1 b))
  have hsplit : ∀ ω, -Real.log (aux_sym_297 (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (aux_sym_297 fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (aux_lt_lem_1348 Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← log_card_eq_lem_3] at h
  rw [auxDef_8574]
  linarith

private theorem log_card_le_of_finset_lem_17 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    auxDef_8574 Y Z ≤ Real.binEntropy (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) +
      (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with h_step_54887 | h_step_54887
  · simp [aux_eq_zero_lem_158, aux_sym_297]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := aux_sym_297 fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := aux_le_lem_3916 _
  have aux_sym_3785 : ε ≤ 1 := aux_le_lem_1744 _
  have hright : aux_sym_297 (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := aux_eq_lem_2736 _
  have h := log_card_le_of_finset_lem_23 Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (aux_lt_lem_964 (ω := ω) hω) hk
      · exact hright ▸ aux_lt_lem_964 (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 aux_sym_3785])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h_step_33476 : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have h_step_4005 : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right h_step_33476 (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right h_step_4005 (sub_nonneg.2 aux_sym_3785)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [card_sum_eq_lem_16, hright, ← hε] at h
  have aux_sym_5417 : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem log_card_le_of_finset_lem_5 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with h_step_54887 | h_step_54887
  · simpa only [aux_eq_zero_lem_1181] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := aux_sym_848 Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [aux_eq_lem_12277, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end aux_sym_6476

theorem aux_le_lem_3256 (Y : Ω → α) (Z : Ω → β) : auxDef_8574 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [log_card_eq_lem_3]
  exact log_card_le_of_finset_lem_23 Y Z (fun a _ => aux_sym_297 fun ω => Y ω = a) (aux_lt_lem_1348 Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => aux_le_lem_3916 _) fun _ => sum_le_of_finset_lem_95 Y hY
theorem aux_sym_2300 [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    auxDef_8574 Y Z ≤ Real.binEntropy (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) +
      (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  log_card_le_of_finset_lem_17 Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem aux_sym_9130 (p : Ω → Prop) : 0 ≤ aux_sym_297 p := aux_le_lem_3916 p
theorem aux_sym_607 (p : Ω → Prop) : aux_sym_297 p ≤ 1 := aux_le_lem_1744 p
theorem aux_le_lem_8290 (Y : Ω → α) : 0 ≤ H Y := by
  rw [log_card_eq_lem_3]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (aux_sym_9130 _) (aux_sym_607 _)))
    (Nat.cast_nonneg _)
theorem aux_le_lem_4505 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  aux_le_lem_9674 h
theorem aux_eq_lem_11571 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (aux_le_lem_4505 fun ω ω' => (h ω ω').1) (aux_le_lem_4505 fun ω ω' => (h ω ω').2)
theorem aux_eq_lem_4749 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, aux_sym_297 (fun ω' => p (e ω')) = aux_sym_297 p := fun p => by
    unfold aux_sym_297
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [log_card_eq_lem_3, log_card_eq_lem_3, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem log_card_le_lem_38 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  log_card_le_of_finset_lem_5 Y fun _ => Finset.mem_univ _
theorem log_card_eq_lem_16 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (aux_sym_297 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := log_card_eq_lem_3 Y
theorem log_card_eq_lem_8 [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, aux_sym_297 (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [log_card_eq_lem_3]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact aux_eq_lem_12277 _
theorem aux_le_lem_268 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := aux_le_lem_3256 Y Z
  rw [auxDef_8574] at this; linarith
theorem aux_eq_lem_12080 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, aux_sym_297 (fun ω => Y ω = a ∧ Z ω = b) =
    aux_sym_297 (fun ω => Y ω = a) * aux_sym_297 fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [log_card_eq_lem_3, log_card_eq_lem_3 Y, log_card_eq_lem_3 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (aux_lt_lem_1348 Y ω).ne' (aux_lt_lem_1348 Z ω).ne', neg_add]
theorem log_card_le_of_finset_lem_7 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    auxDef_8574 Y Z ≤ Real.binEntropy (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) +
      (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := log_card_le_of_finset_lem_17 Y Z f s hs
end aux_sym_10343

end aux_sym_4249
