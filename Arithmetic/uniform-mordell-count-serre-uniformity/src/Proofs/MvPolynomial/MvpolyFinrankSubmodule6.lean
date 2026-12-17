import Proofs.MvPolynomial.MvpolyFinrankSubmodule4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace MvpolyFinrankNs5

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_of_submodule_lem_5 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem aux_lem_25476 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem le_of_submodule_lem_22 (A B : Submodule K W) : 0 ≤ finrankSubmoduleDef_10 A B := by
  have := aux_lem_25476 (le_sup_right : B ≤ A ⊔ B)
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem finrank_le_of_submodule_lem_6 (A B : Submodule K W) : finrankSubmoduleDef_10 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem eq_zero_of_submodule_lem_10 {A B : Submodule K W} (h : A ≤ B) : finrankSubmoduleDef_10 A B = 0 := by
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; rw [sup_eq_right.2 h, sub_self]

theorem le_of_submodule_lem_50 (A B C : Submodule K W) : finrankSubmoduleDef_10 A C ≤ finrankSubmoduleDef_10 A B + finrankSubmoduleDef_10 B C := by
  have h1 := finrank_of_submodule_lem_5 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    aux_lem_25476 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    aux_lem_25476 (le_inf le_sup_right le_sup_left)
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem le_of_submodule_lem_58 (A B C : Submodule K W) : finrankSubmoduleDef_10 A (B ⊓ C) ≤ finrankSubmoduleDef_10 A B + finrankSubmoduleDef_10 A C := by
  have h1 := finrank_of_submodule_lem_5 (A ⊔ B) (A ⊔ C)
  have h2 := finrank_of_submodule_lem_5 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    aux_lem_25476 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    aux_lem_25476 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem le_of_submodule_lem_37 (A A' C : Submodule K W) : finrankSubmoduleDef_10 (A ⊔ A') C ≤ finrankSubmoduleDef_10 A C + finrankSubmoduleDef_10 A' C := by
  have h1 := finrank_of_submodule_lem_5 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    aux_lem_25476 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    aux_lem_25476 (le_inf le_sup_right le_sup_right)
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem finrank_of_submodule_lem_3 (A A' : Submodule K W) :
    finrankSubmoduleDef_10 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_step_44587 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have h_step_21217 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem aux_le_lem_6741 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one' {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

end MvpolyFinrankNs5

open MvpolyFinrankNs5 in
theorem eval_eq_of_prime_lem_2 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x : aux_sym_7815 (AuxNs4792 ι V)) :
    x.eval (auxDef_2058 p dep N y) = (aux_sym_5434 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (auxDef_2058 p dep N y) ⊔ x'.eval (auxDef_2058 p dep N y) = (aux_sym_5434 p dep N y x ⊓ aux_sym_5434 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (auxDef_2058 p dep N y) ⊓ x'.eval (auxDef_2058 p dep N y) = (aux_sym_5434 p dep N y x ⊔ aux_sym_5434 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

open MvpolyFinrankNs5 in
theorem aux_sym_173 : AuxNs335 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N) := Nat.cast_nonneg _
  have ev : ∀ w : aux_sym_7815 (AuxNs4792 ι V), w.eval (auxDef_2058 p dep N y) = (aux_sym_5434 p dep N y w).dualAnnihilator :=
    eval_eq_of_prime_lem_2 p dep N y
  refine ⟨ev x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold aux_sym_8177 finrankSubmoduleDef_5; rw [ev, ev, finrank_of_submodule_lem_3]
  · exact div_nonneg (le_of_submodule_lem_22 _ _) hd
  · exact div_le_one' (finrank_le_of_submodule_lem_6 _ _) hd
  · intro h
    unfold aux_sym_8177
    rw [ev, ev, eq_zero_of_submodule_lem_10 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold aux_sym_8177; exact aux_le_lem_6741 (le_of_submodule_lem_50 _ _ _) hd
  · unfold aux_sym_8177
    exact aux_le_lem_6741 (by
      show finrankSubmoduleDef_10 _ (x'.eval (auxDef_2058 p dep N y) ⊓ x''.eval (auxDef_2058 p dep N y)) ≤ _
      exact le_of_submodule_lem_58 _ _ _) hd
  · unfold aux_sym_8177
    exact aux_le_lem_6741 (by
      show finrankSubmoduleDef_10 (x.eval (auxDef_2058 p dep N y) ⊔ x'.eval (auxDef_2058 p dep N y)) _ ≤ _
      exact le_of_submodule_lem_37 _ _ _) hd

end aux_sym_5167.aux_sym_10514
