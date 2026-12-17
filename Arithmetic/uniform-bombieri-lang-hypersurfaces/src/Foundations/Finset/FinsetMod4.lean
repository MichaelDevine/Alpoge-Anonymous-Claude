module
public import Foundations.Finset.FinsetSum

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

variable {T s s' : ℕ} {Var : Type}

noncomputable def aux_sym_7789 (n k : ℕ) : Fin n → F := Function.invFun aux_sym_8261 k
lemma aux_sym_845 {n k} (h : k < 2 ^ n) : aux_sym_8261 (aux_sym_7789 n k) = k :=
  Function.invFun_eq ⟨finFunctionFinEquiv.symm ⟨k, h⟩, by simp [aux_sym_8261]⟩

variable {l : ℕ} {K : Type}

lemma aux_decl_831 {q j : ℕ} (S : Finset ℕ) (hS : ∀ a ∈ S, ∀ c ∈ S, ∀ b, a ≤ b → b ≤ c → b ∈ S) :
    #{p ∈ S | p % q = j} * q ≤ #S + q := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  have := card_le_card_of_injOn (s := {p ∈ S | p % q = j} ×ˢ range q) (t := S ∪ Ioc (S.max' h) (S.max' h + q))
    (fun x => x.1 + x.2) (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      have := S.le_max' _ (mem_filter.1 h1).1
      have := mem_range.1 h2
      beta_reduce
      refine mem_union.2 (or_iff_not_imp_right.2 fun h3 => hS _ (mem_filter.1 h1).1 _ (S.max'_mem h) _ (by omega) ?_)
      rw [mem_Ioc] at h3; omega) fun x hx y hy (e : x.1 + x.2 = y.1 + y.2) => by
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨h3, h4⟩ := mem_product.1 hy
      have : x.2 = y.2 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel
        ((mem_filter.1 h1).2.trans (mem_filter.1 h3).2.symm) (congrArg (· % q) e)) (mem_range.1 h2) (mem_range.1 h4)
      exact Prod.ext (by omega) this
  simpa using this.trans (card_union_le _ _)

end Comp
