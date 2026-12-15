import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54Part2
import Proofs.WittSubspace.WittSubspaceNs738WittEq70Part2
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646Part2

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

theorem matrix_linear_mem_of_mvpoly_poly_lem_50 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)) (hP : P.totalDegree ≤ k) :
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

theorem matrix_linear_mem_of_mvpoly_poly_lem_178 (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : CombinatoricsGraphNs4 (fun _ : κ => n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c))
      (monomial B 1) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) l) := fun l => by
    have h := witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) := fun c => by
    have h := WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_64 (WittSubspaceNs372.mono_mem_lem_16 (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : MatrixLinearNs370.AlgClosureLoc6 p)) ∈ IsSubmoduleAbsLePred p (fun _ : κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (deg_ne_lem p 1 B) := by
    refine supp_iff_lem_50.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hz hA

end h_step_hyp_10470

theorem mvpoly_poly_supp_subset_lem_2 : MvpolyPolyPrimeStruct12 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact matrix_linear_prop_lem_1040 (matrix_linear_mem_of_mvpoly_poly_lem_50 hn _ h1)
  · intro B
    exact matrix_linear_prop_lem_1040 (matrix_linear_mem_of_mvpoly_poly_lem_178 ρ hρ hn B)

end Arithmetic2.ConstantTuple
