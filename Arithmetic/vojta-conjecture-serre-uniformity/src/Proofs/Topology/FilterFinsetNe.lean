module

public import Proofs.Topology.FilterFinsetCardEq

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem aux_ne_lem_222 [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V) (h : u ≠ q)
    (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        aux_sym_8914 q G = aux_decl_727 (fun v a b => if B v a b then 1 else 0) (aux_sym_6806 (aux_sym_8914 u G) (finset_aux (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧ if v = u then b.1.2 = b.2 else
    b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), fun v hu hq a b => ?_, fun G => funext fun z => ?_⟩
  · simp [hu, hq, Prod.ext_iff, and_assoc]
  rw [prod_eq_lem_53 _ _ z fun v =>
    (((z v).1, if v = u then (z q).2 else a₀), if v = u ∨ v = q then (z q).2 else a₀)]
  · rw [prod_eq_one, one_mul]
    · simp [aux_sym_6806, aux_sym_8914, finset_aux]
    · intro v _
      by_cases hu : v = u
      · simp [hu]
      · by_cases hq : v = q
        · subst hq
          simp [hu]
        · simp [hu, hq]
  · intro w hw aux_sym_8036
    have h_step_34750 : (w u).2 = (w q).2 := by
      by_contra hc
      exact aux_sym_8036 (by simp [aux_sym_6806, finset_aux, hc])
    have hq : (w q).2 = (z q).2 := by
      have := hw q
      simp [h.symm] at this
      exact this.2.2
    funext v
    have aux_sym_6589 := hw v
    by_cases hu : v = u
    · subst hu
      simp at aux_sym_6589
      simp [Prod.ext_iff, aux_sym_6589.1, aux_sym_6589.2, h_step_34750, hq]
    · by_cases hq' : v = q
      · subst hq'
        simp [hu] at aux_sym_6589
        simp [Prod.ext_iff, hu, aux_sym_6589]
      · simp [hu, hq'] at aux_sym_6589
        simp [Prod.ext_iff, hu, hq', aux_sym_6589]

end aux_sym_4249
