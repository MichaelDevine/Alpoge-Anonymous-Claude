import Proofs.PolynomialRings.ConstantTuplePolynomialRings454
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section h_step_hyp_10470
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem matrix_linear_prop_lem_1070 :
    IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n =
      rename (WittSubspaceNs372.IsPrimeEqPred54 (h_step_hyp_6540 := fun _ : ι => n) (dep := absDef_140 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem matrix_linear_prop_lem_1040 {γ : ℝ} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)} (hQ : Q ∈ IsSubmoduleAbsLePred p _ _ 1 γ) :
    IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n Q ∈ IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
  rw [matrix_linear_prop_lem_1070]
  exact WittSubspaceNs372.witt_subspace_mem_lem_462 _ hQ

theorem matrix_linear_mem_of_mvpoly_poly_lem_50 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))
    (hP : P.totalDegree ≤ k) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) P ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [supp_iff_lem_32.1 h a ha]
  have h_le_hyp_6670 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast h_le_hyp_6670

end h_step_hyp_10470

end Arithmetic2.ConstantTuple
