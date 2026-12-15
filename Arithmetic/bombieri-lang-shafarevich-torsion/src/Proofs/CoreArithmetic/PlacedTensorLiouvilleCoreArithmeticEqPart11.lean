module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart15

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem core_arithmetic_eq_lem_22608 [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V) (h : u ≠ q)
    (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        val_iff_lem_392 q G = tensorLiouvilleDef_120 (fun v a b => if B v a b then 1 else 0) (tensorKronecker (val_iff_lem_392 u G) (core_arithmetic_prop_lem_1934 (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧ if v = u then b.1.2 = b.2 else
    b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), fun v hu hq a b => ?_, fun G => funext fun z => ?_⟩
  · simp [hu, hq, Prod.ext_iff, and_assoc]
  rw [prod_eq_lem_186 _ _ z fun v =>
    (((z v).1, if v = u then (z q).2 else a₀), if v = u ∨ v = q then (z q).2 else a₀)]
  · rw [prod_eq_one, one_mul]
    · simp [tensorKronecker, val_iff_lem_392, core_arithmetic_prop_lem_1934]
    · intro v _
      by_cases hu : v = u
      · simp [hu]
      · by_cases hq : v = q
        · subst hq
          simp [hu]
        · simp [hu, hq]
  · intro w hw coeff_ne_zero_of_val_lem
    have h_eq_hyp_6054 : (w u).2 = (w q).2 := by
      by_contra hc
      exact coeff_ne_zero_of_val_lem (by simp [tensorKronecker, core_arithmetic_prop_lem_1934, hc])
    have hq : (w q).2 = (z q).2 := by
      have := hw q
      simp [h.symm] at this
      exact this.2.2
    funext v
    have core_arithmetic_eq_lem_15176 := hw v
    by_cases hu : v = u
    · subst hu
      simp at core_arithmetic_eq_lem_15176
      simp [Prod.ext_iff, core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2, h_eq_hyp_6054, hq]
    · by_cases hq' : v = q
      · subst hq'
        simp [hu] at core_arithmetic_eq_lem_15176
        simp [Prod.ext_iff, hu, core_arithmetic_eq_lem_15176]
      · simp [hu, hq'] at core_arithmetic_eq_lem_15176
        simp [Prod.ext_iff, hu, hq', core_arithmetic_eq_lem_15176]

end PlacedTensorLiouville
