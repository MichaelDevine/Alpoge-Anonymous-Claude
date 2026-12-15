module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart28

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem core_arithmetic_eq_lem_22608 [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V)
    (h : u ≠ q) (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        val_iff_lem_392 q G =
          tensorLiouvilleDef_120 (fun v a b => if B v a b then 1 else 0) (tensorKronecker (val_iff_lem_392 u G) (core_arithmetic_prop_lem_1934 (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧
    if v = u then b.1.2 = b.2 else b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), ?_, fun G => ?_⟩
  · intro v hu hq a b
    simp [hu, hq, Prod.ext_iff, and_assoc]
  funext x
  rw [prod_eq_lem_186 _ _ x fun v =>
    (((x v).1, if v = u then (x q).2 else a₀), if v = u ∨ v = q then (x q).2 else a₀)]
  · rw [Finset.prod_eq_one fun v _ => by
      by_cases v = u <;> by_cases v = q <;> subst_vars <;> simp_all]
    simp [tensorKronecker, val_iff_lem_392, core_arithmetic_prop_lem_1934]
  intro y hB hT
  have h_mem_hyp_3092 : (y u).2 = (y q).2 := by
    by_contra coeff_ne_zero_of_val_lem
    exact right_ne_zero_of_mul hT (by simp [core_arithmetic_prop_lem_1934, coeff_ne_zero_of_val_lem])
  have := hB q
  simp [h.symm] at this
  funext v
  have := hB v
  clear hB hT
  by_cases v = u <;> by_cases v = q <;> subst_vars <;> simp_all [Prod.ext_iff]

end PlacedTensorLiouville
