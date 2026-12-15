import Proofs.MatrixLinear.ConstantTupleFinrankSubmodule4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearLinNs

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_eq_of_submodule_lem_24 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_le_of_submodule_lem_38 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem matrix_linear_le_of_submodule_lem_28 (A B : Submodule K W) : 0 ≤ finrankSubmoduleDef_6 A B := by
  have := finrank_le_of_submodule_lem_38 (le_sup_right : B ≤ A ⊔ B)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem finrank_le_of_submodule_lem_10 (A B : Submodule K W) : finrankSubmoduleDef_6 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem submodule_eq_zero_lem_44 {A B : Submodule K W} (h : A ≤ B) : finrankSubmoduleDef_6 A B = 0 := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; rw [sup_eq_right.2 h, sub_self]

theorem matrix_linear_le_of_submodule_lem_64 (A B C : Submodule K W) : finrankSubmoduleDef_6 A C ≤ finrankSubmoduleDef_6 A B + finrankSubmoduleDef_6 B C := by
  have h1 := finrank_eq_of_submodule_lem_24 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_38 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_38 (le_inf le_sup_right le_sup_left)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem matrix_linear_le_of_submodule_lem_78 (A B C : Submodule K W) : finrankSubmoduleDef_6 A (B ⊓ C) ≤ finrankSubmoduleDef_6 A B + finrankSubmoduleDef_6 A C := by
  have h1 := finrank_eq_of_submodule_lem_24 (A ⊔ B) (A ⊔ C)
  have h2 := finrank_eq_of_submodule_lem_24 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_38 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_38 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem matrix_linear_le_of_submodule_lem_46 (A A' C : Submodule K W) : finrankSubmoduleDef_6 (A ⊔ A') C ≤ finrankSubmoduleDef_6 A C + finrankSubmoduleDef_6 A' C := by
  have h1 := finrank_eq_of_submodule_lem_24 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_38 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_38 (le_inf le_sup_right le_sup_right)
  unfold PlacedTensorLiouville.MatrixLinearNs1650.finrankSubmoduleDef_6; linarith

theorem finrank_eq_of_submodule_lem_14 (A A' : Submodule K W) :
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

theorem matrix_linear_le_lem_1562 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one' {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

end MatrixLinearLinNs

open MatrixLinearLinNs in
theorem matrix_linear_eq_of_prime_lem_82 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    x.eval (submoduleAbsDef_8 p dep N y) = (submoduleAbsDef_12 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleAbsDef_8 p dep N y) ⊔ x'.eval (submoduleAbsDef_8 p dep N y) = (submoduleAbsDef_12 p dep N y x ⊓ submoduleAbsDef_12 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submoduleAbsDef_8 p dep N y) ⊓ x'.eval (submoduleAbsDef_8 p dep N y) = (submoduleAbsDef_12 p dep N y x ⊔ submoduleAbsDef_12 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

open MatrixLinearLinNs in
theorem coreArithmeticDef_42 : SchemesCurvesNs34 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) := Nat.cast_nonneg _
  have ev : ∀ w : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), w.eval (submoduleAbsDef_8 p dep N y) = (submoduleAbsDef_12 p dep N y w).dualAnnihilator :=
    matrix_linear_eq_of_prime_lem_82 p dep N y
  refine ⟨ev x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsConvexMeasureLePred102 finrankSubmoduleDef_4; rw [ev, ev, finrank_eq_of_submodule_lem_14]
  · exact div_nonneg (matrix_linear_le_of_submodule_lem_28 _ _) hd
  · exact div_le_one' (finrank_le_of_submodule_lem_10 _ _) hd
  · intro h
    unfold IsConvexMeasureLePred102
    rw [ev, ev, submodule_eq_zero_lem_44 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold IsConvexMeasureLePred102; exact matrix_linear_le_lem_1562 (matrix_linear_le_of_submodule_lem_64 _ _ _) hd
  · unfold IsConvexMeasureLePred102
    exact matrix_linear_le_lem_1562 (by
      show finrankSubmoduleDef_6 _ (x'.eval (submoduleAbsDef_8 p dep N y) ⊓ x''.eval (submoduleAbsDef_8 p dep N y)) ≤ _
      exact matrix_linear_le_of_submodule_lem_78 _ _ _) hd
  · unfold IsConvexMeasureLePred102
    exact matrix_linear_le_lem_1562 (by
      show finrankSubmoduleDef_6 (x.eval (submoduleAbsDef_8 p dep N y) ⊔ x'.eval (submoduleAbsDef_8 p dep N y)) _ ≤ _
      exact matrix_linear_le_of_submodule_lem_46 _ _ _) hd

end Arithmetic2.ConstantTuple
