module

public import Proofs.Topology.FilterFinsetCardEq2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem aux_ne_lem_222 [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V)
    (h : u ≠ q) (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        aux_sym_8914 q G =
          aux_decl_727 (fun v a b => if B v a b then 1 else 0) (aux_sym_6806 (aux_sym_8914 u G) (finset_aux (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧
    if v = u then b.1.2 = b.2 else b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), ?_, fun G => ?_⟩
  · intro v hu hq a b
    simp [hu, hq, Prod.ext_iff, and_assoc]
  funext x
  rw [prod_eq_lem_53 _ _ x fun v =>
    (((x v).1, if v = u then (x q).2 else a₀), if v = u ∨ v = q then (x q).2 else a₀)]
  · rw [Finset.prod_eq_one fun v _ => by
      by_cases v = u <;> by_cases v = q <;> subst_vars <;> simp_all]
    simp [aux_sym_6806, aux_sym_8914, finset_aux]
  intro y hB hT
  have h_step_39948 : (y u).2 = (y q).2 := by
    by_contra aux_sym_8036
    exact right_ne_zero_of_mul hT (by simp [finset_aux, aux_sym_8036])
  have := hB q
  simp [h.symm] at this
  funext v
  have := hB v
  clear hB hT
  by_cases v = u <;> by_cases v = q <;> subst_vars <;> simp_all [Prod.ext_iff]

end aux_sym_4249
