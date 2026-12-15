import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

namespace Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232

open Arithmetic2.V.EffectiveForm

abbrev IsCombinatoricsGraphLePred48 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ) : Prop := ∀ ⦃n x⦄, x ≤ H^[n] b → F x ≤ H^[n + c] b

abbrev IsCombinatoricsGraphLePred38 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y⦄, x ≤ H^[n] b → y ≤ H^[n] b → F x y ≤ H^[n + c] b

abbrev IsCombinatoricsGraphLePred30 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → F x y z ≤ H^[n + c] b

abbrev IsCombinatoricsGraphLePred56 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z u⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → u ≤ H^[n] b → F x y z u ≤ H^[n + c] b

variable {H F : ℕ → ℕ} {b n x y m : ℕ}

theorem combinatorics_graph_le_lem_32 (hx : x ≤ m) : x - y ≤ m := (Nat.sub_le _ _).trans hx

theorem combinatorics_graph_le_lem_12 (hx : x ≤ m) : x / y ≤ m := (Nat.div_le_self _ _).trans hx

variable (h : CoreArithmeticNs3170 H)
include h

theorem sum_le_lem_896 (hx : x ≤ 1000) (hn : 2 ≤ n) : x ≤ H^[n] b := h.up (hx.trans (h.core_arithmetic_le_lem_2840 b)) hn

theorem log_card_sum_le_lem_2 (c : ℕ) (hm : m ≤ H^[n] b) (hF : ∀ i, i ≤ H^[n] b → F i ≤ H^[n + c] b) :
    ∑ i ∈ Finset.range m, F i ≤ H^[n + c + 1] b := by
  have := Finset.sum_le_card_nsmul _ F _ fun i hi => hF i ((Finset.mem_range.1 hi).le.trans hm)
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (h.tensor_liouville_le_lem_8 (h.up hm (Nat.le_add_right _ _)) le_rfl)

theorem combinatorics_graph_eq_lem_408 (hF : ∀ t, F t ≤ H t) : IsCombinatoricsGraphLePred48 H b 1 F := fun _ _ hx => (hF _).trans (h.abelian_heights_le_lem_2 hx)

end Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232
