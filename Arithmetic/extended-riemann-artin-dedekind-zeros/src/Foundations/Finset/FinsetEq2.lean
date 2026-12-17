module
public import Foundations.Finset.FinsetCardSum5

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : aux_decl_822 K V → ℝ} {u v w : V}

lemma aux_eq_lem_134 (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by
  simp

end aux_sym_6343
