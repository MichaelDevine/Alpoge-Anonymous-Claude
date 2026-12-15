import Proofs.MatrixLinear.CoreArithmeticNs200PrimeStruct82
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open scoped NNReal BigOperators
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem matrix_linear_prop_lem_2558 {γ : ℝ} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n}
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ _ 1 γ) :
    primeDef_264 (κ := κ) (φ := φ) (s := s) p n Q ∈ IsSubmoduleAbsLePred p (primeDef_182 ι κ φ n s) _ 1 γ :=
  WittSubspaceNs372.witt_subspace_mem_lem_462 (dep := primeDef_182 ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem matrix_linear_mem_of_mvpoly_poly_lem_12 [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)}
    (hP : P.totalDegree ≤ k) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) P ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => supp_iff_lem_50.2 fun a ha => ?_
  rw [supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem witt_subspace_mem_of_coeff_lem_12 [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : CombinatoricsGraphNs4 fun _ : κ => n) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n)
        (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) (monomial B 1) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ)
      1 m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) l) := by
    simpa using witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := MatrixLinearNs370.AlgClosureLoc6 p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) := by
    simpa using WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_64 (WittSubspaceNs372.mono_mem_lem_16 (p := p)) zero_le_one hu (hρ c)
  refine WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hz (supp_iff_lem_50.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem supp_eq_lem_34 : IsMvpolyPolyPrimeLePred := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => matrix_linear_prop_lem_2558 (matrix_linear_mem_of_mvpoly_poly_lem_12 hn ?_),
    fun B => matrix_linear_prop_lem_2558 (witt_subspace_mem_of_coeff_lem_12 ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end ExplicitBounds.CoreArithmeticNs200
