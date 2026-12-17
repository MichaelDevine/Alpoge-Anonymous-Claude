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

private theorem finset_card_eq_lem_18 (p : Ω → Prop) [DecidablePred p] :
    aux_sym_297 p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold aux_sym_297; congr

private theorem aux_le_lem_3916 (p : Ω → Prop) : 0 ≤ aux_sym_297 p := by
  unfold aux_sym_297; positivity

private theorem aux_le_lem_1744 (p : Ω → Prop) : aux_sym_297 p ≤ 1 := by
  unfold aux_sym_297
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

private theorem aux_le_lem_3747 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : aux_sym_297 p ≤ aux_sym_297 q := by
  classical
  rw [finset_card_eq_lem_18, finset_card_eq_lem_18]
  gcongr
  exact h _

private theorem aux_lt_lem_964 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < aux_sym_297 p := by
  classical
  rw [finset_card_eq_lem_18]
  apply div_pos
  · exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩
  · exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩

private theorem aux_lt_lem_1348 (Y : Ω → α) (ω : Ω) : 0 < aux_sym_297 fun ω' => Y ω' = Y ω :=
  aux_lt_lem_964 (rfl : Y ω = Y ω)

private theorem aux_eq_lem_2736 [Nonempty Ω] (p : Ω → Prop) : aux_sym_297 (fun ω => ¬ p ω) = 1 - aux_sym_297 p := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [finset_card_eq_lem_18, finset_card_eq_lem_18, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc, ← Nat.cast_add,
    add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem aux_eq_lem_12531 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (p : Ω → Prop) :
    aux_sym_297 (fun ω' => p (e ω')) = aux_sym_297 p := by
  classical
  rw [finset_card_eq_lem_18, finset_card_eq_lem_18, Fintype.card_congr e, ← Finset.sum_boole, ← Finset.sum_boole]
  rw [Equiv.sum_comp e (fun ω => if p ω then (1 : ℝ) else 0)]

private theorem aux_eq_lem_10868 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, aux_sym_297 (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := Y)
    (fun ω _ => hs ω) (fun ω => g (Y ω)), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finset_card_eq_lem_18, Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem card_sum_eq_lem_16 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = aux_sym_297 p * x + aux_sym_297 (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, finset_card_eq_lem_18, finset_card_eq_lem_18 (fun ω => ¬ p ω),
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem aux_eq_lem_12277 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem aux_le_lem_1525 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω := by
  gcongr with ω
  exact h ω

private theorem sum_le_of_finset_lem_95 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, aux_sym_297 (fun ω => Y ω = a) ≤ 1 := by
  have h := aux_eq_lem_10868 Y (fun _ => (1 : ℝ)) hs
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h]
  exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)

private theorem log_card_eq_lem_3 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (aux_sym_297 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [aux_eq_lem_10868 Y (fun a => -Real.log (aux_sym_297 fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

private theorem aux_eq_zero_lem_1181 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H]

private theorem aux_le_lem_9674 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  rw [log_card_eq_lem_3, log_card_eq_lem_3]
  apply aux_le_lem_1525
  intro ω
  exact neg_le_neg (Real.log_le_log (aux_lt_lem_1348 Z ω) (aux_le_lem_3747 fun ω' h_step_22505 => h ω' ω h_step_22505))

private theorem aux_sym_848 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [aux_eq_lem_10868 Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (aux_sym_297 fun ω => Y ω = a) +
      ((aux_sym_297 fun ω => Y ω = a) - q a) ≤ (aux_sym_297 fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := aux_lt_lem_1348 Y ω
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)
    rw [Real.log_div (hq ω).ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have he : (aux_sym_297 fun ω' => Y ω' = Y ω) * (q (Y ω) / (aux_sym_297 fun ω' => Y ω' = Y ω) - 1) =
        q (Y ω) - aux_sym_297 fun ω' => Y ω' = Y ω := by field_simp
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y,
      aux_sym_297 fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with h_step_54887 | h_step_54887
    · simp
    have h := aux_eq_lem_10868 Y (fun _ => (1 : ℝ)) ht
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hc] at h
    rw [← h]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h0 a ha) h1
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs ω
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

private theorem log_card_le_of_finset_lem_23 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    auxDef_8574 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have aux_sym_5944 : ∀ ω, Z ω ∈ Finset.univ.image Z :=
    fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hw : ∑ x ∈ s ×ˢ Finset.univ.image Z, (aux_sym_297 fun ω => Z ω = x.2) * r x.1 x.2 ≤ 1 := by
    rw [Finset.sum_product_right]
    calc ∑ b ∈ Finset.univ.image Z, ∑ a ∈ s, (aux_sym_297 fun ω => Z ω = b) * r a b
        = ∑ b ∈ Finset.univ.image Z, (aux_sym_297 fun ω => Z ω = b) * ∑ a ∈ s, r a b := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.image Z, aux_sym_297 fun ω => Z ω = b :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (aux_le_lem_3916 _) (h1 b)
      _ ≤ 1 := sum_le_of_finset_lem_95 Z aux_sym_5944
  have hg := aux_sym_848 (fun ω => (Y ω, Z ω)) (fun x => (aux_sym_297 fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (aux_lt_lem_1348 Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, aux_sym_5944 ω⟩) (fun x _ => mul_nonneg (aux_le_lem_3916 _) (h0 _ _)) hw
  have e : ∀ ω, -Real.log ((aux_sym_297 fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (aux_sym_297 fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (aux_lt_lem_1348 Z ω).ne' (hr ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, add_div, ← log_card_eq_lem_3 Z] at hg
  unfold auxDef_8574
  linarith

private theorem log_card_le_of_finset_lem_17 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) :
    auxDef_8574 Y Z ≤ Real.binEntropy (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) +
      (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with h_step_54887 | h_step_54887
  · simp [auxDef_8574, aux_eq_zero_lem_1181, aux_sym_297]
  have h_step_36316 : Ω := h_step_54887.some
  set ε := aux_sym_297 fun ω => Y ω ≠ f (Z ω) with hε
  have aux_sym_9897 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs h_step_36316⟩
  have hε0 : 0 ≤ ε := aux_le_lem_3916 _
  have aux_sym_3785 : ε ≤ 1 := aux_le_lem_1744 _
  have hn : aux_sym_297 (fun ω => ¬ Y ω = f (Z ω)) = ε := rfl
  have h_step_6258 : aux_sym_297 (fun ω => Y ω = f (Z ω)) = 1 - ε := by
    have := aux_eq_lem_2736 (fun ω => Y ω = f (Z ω))
    rw [hn] at this
    linarith
  have hq : 0 ≤ ε / s.card := div_nonneg hε0 aux_sym_9897.le
  let r : α → β → ℝ := fun a b => if a = f b then 1 - ε else ε / s.card
  have hr : ∀ ω, 0 < r (Y ω) (Z ω) := by
    intro ω
    by_cases h : Y ω = f (Z ω)
    · simp only [r, h, ↓reduceIte]
      have := aux_lt_lem_964 (p := fun ω => Y ω = f (Z ω)) h
      linarith
    · simp only [r, h, ↓reduceIte]
      exact div_pos (aux_lt_lem_964 (p := fun ω => Y ω ≠ f (Z ω)) h) aux_sym_9897
  have h0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    simp only [r]
    split_ifs <;> linarith
  have h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1 := by
    intro b
    calc ∑ a ∈ s, r a b ≤ ∑ a ∈ s, ((if a = f b then 1 - ε else 0) + ε / s.card) :=
          Finset.sum_le_sum fun a _ => by simp only [r]; split_ifs <;> linarith
      _ = (if f b ∈ s then 1 - ε else 0) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ aux_sym_9897.ne']
      _ ≤ 1 := by split_ifs <;> linarith
  have hm := log_card_le_of_finset_lem_23 Y Z r hr s hs h0 h1
  have e : ∀ ω, -Real.log (r (Y ω) (Z ω)) =
      if Y ω = f (Z ω) then -Real.log (1 - ε) else -Real.log (ε / s.card) := by
    intro ω
    simp only [r]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, card_sum_eq_lem_16 (fun ω => Y ω = f (Z ω)), h_step_6258, hn] at hm
  refine hm.trans (le_of_eq ?_)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  by_cases hz : ε = 0
  · simp [hz]
  · rw [Real.log_div hz aux_sym_9897.ne']
    ring

private theorem log_card_le_of_finset_lem_5 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with h_step_54887 | h_step_54887
  · rw [aux_eq_zero_lem_1181]
    exact Real.log_natCast_nonneg _
  have aux_sym_9897 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs h_step_54887.some⟩
  have h := aux_sym_848 Y (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) s hs
    (fun _ _ => by positivity)
    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel aux_sym_9897.ne']))
  rwa [aux_eq_lem_12277, one_div, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end aux_sym_6476

theorem aux_le_lem_3256 (Y : Ω → α) (Z : Ω → β) : auxDef_8574 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have h := log_card_le_of_finset_lem_23 Y Z (fun a _ => aux_sym_297 fun ω => Y ω = a) (fun ω => aux_lt_lem_1348 Y ω) _ hY
    (fun _ _ => aux_le_lem_3916 _) (fun _ => sum_le_of_finset_lem_95 Y hY)
  rwa [← log_card_eq_lem_3 Y] at h
theorem aux_sym_2300 [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    auxDef_8574 Y Z ≤ Real.binEntropy (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) +
      (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  have h := log_card_le_of_finset_lem_17 Y Z f Finset.univ fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
variable {γ : Type*}
theorem aux_sym_9130 (p : Ω → Prop) : 0 ≤ aux_sym_297 p := aux_le_lem_3916 p
theorem aux_sym_607 (p : Ω → Prop) : aux_sym_297 p ≤ 1 := aux_le_lem_1744 p
theorem aux_le_lem_8290 (Y : Ω → α) : 0 ≤ H Y := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => Real.negMulLog_nonneg (aux_le_lem_3916 _) (aux_le_lem_1744 _)
theorem aux_le_lem_4505 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := aux_le_lem_9674 h
theorem aux_eq_lem_11571 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (aux_le_lem_9674 fun ω ω' => (h ω ω').1) (aux_le_lem_9674 fun ω ω' => (h ω ω').2)
theorem aux_eq_lem_4749 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  rw [log_card_eq_lem_3, log_card_eq_lem_3, Fintype.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact congrArg (fun t => -Real.log t) (aux_eq_lem_12531 e fun x => Y x = Y (e ω))
theorem log_card_le_lem_38 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  have h := log_card_le_of_finset_lem_5 Y (s := Finset.univ) fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
theorem log_card_eq_lem_16 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (aux_sym_297 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := log_card_eq_lem_3 Y
theorem log_card_eq_lem_8 [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, aux_sym_297 (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [log_card_eq_lem_3]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact aux_eq_lem_12277 _
theorem aux_le_lem_268 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have h := aux_le_lem_3256 Y Z
  unfold auxDef_8574 at h
  linarith
theorem aux_eq_lem_12080 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, aux_sym_297 (fun ω => Y ω = a ∧ Z ω = b) =
    aux_sym_297 (fun ω => Y ω = a) * aux_sym_297 fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [log_card_eq_lem_3, log_card_eq_lem_3 Y, log_card_eq_lem_3 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : (aux_sym_297 fun ω' => (Y ω', Z ω') = (Y ω, Z ω)) =
      (aux_sym_297 fun ω' => Y ω' = Y ω) * aux_sym_297 fun ω' => Z ω' = Z ω := by
    rw [← h]
    simp only [Prod.mk.injEq]
  rw [e, Real.log_mul (aux_lt_lem_1348 Y ω).ne' (aux_lt_lem_1348 Z ω).ne']
  ring
theorem log_card_le_of_finset_lem_7 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    auxDef_8574 Y Z ≤ Real.binEntropy (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) +
      (aux_sym_297 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := log_card_le_of_finset_lem_17 Y Z f s hs
end aux_sym_10343

end aux_sym_4249
