import Proofs.PolynomialRings.PolynomialRingsNs32MatrixLinearLin

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearLinNs2

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_eq_of_submodule_lem_6 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_le_of_submodule_lem_34 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem matrix_linear_le_of_submodule_lem_30 (A B : Submodule K W) : 0 ≤ finrankSubmoduleDef_6 A B := by
  have := finrank_le_of_submodule_lem_34 (le_sup_right : B ≤ A ⊔ B)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem finrank_le_of_submodule_lem_44 (A B : Submodule K W) : finrankSubmoduleDef_6 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

omit [FiniteDimensional K W] in
theorem submodule_eq_zero_lem_32 {A B : Submodule K W} (h : A ≤ B) : finrankSubmoduleDef_6 A B = 0 := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; rw [sup_eq_right.2 h, sub_self]

theorem matrix_linear_le_of_submodule_lem_42 (A B C : Submodule K W) : finrankSubmoduleDef_6 A C ≤ finrankSubmoduleDef_6 A B + finrankSubmoduleDef_6 B C := by
  have h1 := finrank_eq_of_submodule_lem_6 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (le_inf le_sup_right le_sup_left)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem matrix_linear_le_of_submodule_lem_18 (A B C : Submodule K W) : finrankSubmoduleDef_6 A (B ⊓ C) ≤ finrankSubmoduleDef_6 A B + finrankSubmoduleDef_6 A C := by
  have h1 := finrank_eq_of_submodule_lem_6 (A ⊔ B) (A ⊔ C)
  have h2 := finrank_eq_of_submodule_lem_6 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem matrix_linear_le_of_submodule_lem_76 (A A' C : Submodule K W) : finrankSubmoduleDef_6 (A ⊔ A') C ≤ finrankSubmoduleDef_6 A C + finrankSubmoduleDef_6 A' C := by
  have h1 := finrank_eq_of_submodule_lem_6 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_34 (le_inf le_sup_right le_sup_right)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem finrank_eq_of_submodule_lem_22 (A A' : Submodule K W) :
    finrankSubmoduleDef_6 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_step_hyp_50370 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have h_finrank_eq_hyp_16 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem matrix_linear_le_lem_2310 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem prime_abs_le_lem {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem matrix_linear_eq_of_prime_lem_24 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittSubspaceNs46 p) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    x.eval (submoduleAbsDef_4 p dep N y) = (submoduleAbsDef_22 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊔ x'.eval (submoduleAbsDef_4 p dep N y) =
      (submoduleAbsDef_22 p dep N y x ⊓ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊓ x'.eval (submoduleAbsDef_4 p dep N y) =
      (submoduleAbsDef_22 p dep N y x ⊔ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end MatrixLinearLinNs2

open MatrixLinearLinNs2 in
theorem finrank_le_lem_128 : MatrixLinearLinNs2 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) := Nat.cast_nonneg _
  have he : ∀ w : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), w.eval (submoduleAbsDef_4 p dep N y) = (submoduleAbsDef_22 p dep N y w).dualAnnihilator :=
    matrix_linear_eq_of_prime_lem_24 p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold finrankDef_26 finrankSubmoduleDef_10; rw [he, he, finrank_eq_of_submodule_lem_22]
  · exact div_nonneg (matrix_linear_le_of_submodule_lem_30 _ _) hd
  · exact prime_abs_le_lem (finrank_le_of_submodule_lem_44 _ _) hd
  · intro h
    unfold finrankDef_26
    rw [he, he, submodule_eq_zero_lem_32 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold finrankDef_26; exact matrix_linear_le_lem_2310 (matrix_linear_le_of_submodule_lem_42 _ _ _) hd
  · unfold finrankDef_26
    exact matrix_linear_le_lem_2310 (by
      show finrankSubmoduleDef_6 _ (x'.eval (submoduleAbsDef_4 p dep N y) ⊓ x''.eval (submoduleAbsDef_4 p dep N y)) ≤ _
      exact matrix_linear_le_of_submodule_lem_18 _ _ _) hd
  · unfold finrankDef_26
    exact matrix_linear_le_lem_2310 (by
      show finrankSubmoduleDef_6 (x.eval (submoduleAbsDef_4 p dep N y) ⊔ x'.eval (submoduleAbsDef_4 p dep N y)) _ ≤ _
      exact matrix_linear_le_of_submodule_lem_76 _ _ _) hd

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
