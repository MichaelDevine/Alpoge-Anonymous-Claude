module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.CurveReduction

private theorem card_abs_le_lem_48 {γ : Type*} {n : ℕ} (H : Finite γ → Nat.card γ ≤ n) : Nat.card γ ≤ n := by
  rcases finite_or_infinite γ with hγ | hγ
  · exact H hγ
  · rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le n

end Arithmetic2.CurveReduction

namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170
variable {G f : ℕ → ℕ} (h : CoreArithmeticNs3170 G) {i b x y : ℕ}
include h

theorem core_arithmetic_le_lem_78 (i : ℕ) (hx : x ≤ b) : x ≤ G^[i] b := hx.trans (h.core_arithmetic_le_lem_262 i b)

theorem combinatorics_graph_le_lem_870 {j : ℕ} (hx : x ≤ G^[j] (G^[i] b)) : x ≤ G^[j + i] b :=
  h.up (by rwa [Function.iterate_add_apply]) le_rfl

theorem matrix_linear_le_lem_14 : 1 ≤ G^[i + 1] b := by have := h.artin_galois_le_lem_3310 (i + 1) b; omega

theorem combinatorics_graph_le_lem_30 (hx : x ≤ 1000) : x ≤ G^[i + 2] b := h.up (hx.trans (h.core_arithmetic_le_lem_2840 b)) (by omega)

theorem combinatorics_graph_le_lem_26 (hx : x ≤ G^[i] b) : x + 1 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; have := h.witt_subspace_le_lem_236 (G^[i] b); omega

theorem combinatorics_graph_le_lem_32 (hx : x ≤ G^[i] b) : x - y ≤ G^[i] b := h.up ((Nat.sub_le x y).trans hx) le_rfl

theorem log_card_sum_le_lem_2 {α : Type*} {s : Finset α} {u : α → ℕ} (hs : s.card ≤ G^[i] b) (hu : ∀ a ∈ s, u a ≤ G^[i] b) :
    ∑ a ∈ s, u a ≤ G^[i + 1] b := by
  refine (Finset.sum_le_card_nsmul s u _ hu).trans ?_
  rw [smul_eq_mul]
  exact h.tensor_liouville_le_lem_8 hs le_rfl

theorem card_le_lem_16 {n : ℕ} (hn : n ≤ G^[i] b) : (Finset.range n).card ≤ G^[i] b := by
  rw [Finset.card_range]; exact h.up hn le_rfl

theorem card_le_lem_1088 {α : Type*} [Fintype α] (hα : Nat.card α ≤ G^[i] b) :
    (Finset.univ : Finset α).card ≤ G^[i] b := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h.up hα le_rfl

section Card
variable {α β : Type*}

theorem card_le_lem_784 {n : ℕ} (hn : n ≤ G^[i] b) : Nat.card (Fin n) ≤ G^[i] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h.up hn le_rfl

theorem card_le_lem_34 : Nat.card Unit ≤ G^[i + 1] b := by
  rw [Nat.card_unique]; exact h.matrix_linear_le_lem_14

theorem card_le_lem_1230 : Nat.card Bool ≤ G^[i + 1] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool, Function.iterate_succ_apply']
  have := h.witt_subspace_le_lem_236 (G^[i] b); omega

theorem card_le_lem_396 (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α ⊕ β) ≤ G^[i + 1] b :=
  Arithmetic2.CurveReduction.card_abs_le_lem_48 fun _ => by
    have : Finite α := Finite.of_injective (Sum.inl : α → α ⊕ β) Sum.inl_injective
    have : Finite β := Finite.of_injective (Sum.inr : β → α ⊕ β) Sum.inr_injective
    rw [Nat.card_sum]; exact h.log_le_lem_14 hα hβ

theorem card_le_lem_482 (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α × β) ≤ G^[i + 1] b := by
  rw [Nat.card_prod]; exact h.tensor_liouville_le_lem_8 hα hβ

theorem card_le_lem_160 [Finite α] (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card (α → β) ≤ G^[i + 1] b := by
  rw [Nat.card_fun]; exact h.artin_galois_le_of_nat_deg_lem hβ hα

theorem card_le_lem_1206 [Finite α] {γ : α → Type*} [∀ a, Finite (γ a)] (hα : Nat.card α ≤ G^[i] b)
    (hγ : ∀ a, Nat.card (γ a) ≤ G^[i] b) : Nat.card (Σ a, γ a) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma]; exact h.log_card_sum_le_lem_2 (h.card_le_lem_1088 hα) fun a _ => hγ a

theorem card_le_lem [Finite α] (p : α → Prop) (hα : Nat.card α ≤ G^[i] b) :
    Nat.card {a // p a} ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hα) le_rfl

theorem card_le_lem_168 [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Set α) ≤ G^[i + 1] b := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card]
  exact h.core_arithmetic_le_lem_770 hα

theorem card_le_lem_652 [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Finset α) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, ← Nat.card_eq_fintype_card]
  exact h.core_arithmetic_le_lem_770 hα

theorem card_le_of_inj_lem [Finite β] {u : α → β} (hu : Function.Injective u) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card α ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective u hu).trans hβ) le_rfl

end Card

section Real
variable {r r' : ℝ}

theorem core_arithmetic_eventually_lem (hr : r ≤ (G^[i] b : ℕ)) : ⌈r⌉₊ ≤ G^[i] b := h.up (Nat.ceil_le.mpr hr) le_rfl

theorem combinatorics_graph_le_lem_20 (hx : x ≤ G^[i] b) : (x : ℝ) ≤ (G^[i] b : ℕ) := Nat.cast_le.mpr (h.up hx le_rfl)

theorem combinatorics_graph_le_lem_2032 {j : ℕ} (hr : r ≤ (G^[i] b : ℕ)) (hij : i ≤ j) : r ≤ (G^[j] b : ℕ) :=
  hr.trans (Nat.cast_le.mpr (h.core_arithmetic_le_lem_2330 hij le_rfl))

theorem combinatorics_graph_le_lem_586 (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) : r + r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.log_le_lem_14 (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  linarith

theorem combinatorics_graph_le_lem_1360 (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) (h₀ : 0 ≤ r') :
    r * r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.tensor_liouville_le_lem_8 (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  calc r * r' ≤ (G^[i] b : ℕ) * r' := mul_le_mul_of_nonneg_right hr h₀
    _ ≤ (G^[i] b : ℕ) * (G^[i] b : ℕ) := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
    _ ≤ _ := this

end Real

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170
