import Proofs.CoreArithmetic.WittSubspaceNs1058
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_subspace_eq_lem_720 witt_eq_lem_10 witt_subspace_mem_lem_462)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_588 :
    matrixLinearDef_654 p K r m = rename (IsPrimeEqPred54 (Sum.inl : Fin 2 → MatrixLinearStruct354 r)
      (h_step_hyp_6540 := primeDef_54 2 (m + 1)) (dep := fun _ : MatrixLinearStruct354 r => m + 1) fun _ => rfl) :=
  witt_subspace_eq_lem_720 (p := p) _

private theorem witt_eq_lem_164 (i : Fin 2) :
    WittVector.map (matrixLinearDef_654 p K r m).toRingHom (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K i) =
      threeSiteGhzOrWittVar p (fun _ : MatrixLinearStruct354 r => m + 1) K (.inl i) := by
  rw [witt_subspace_eq_lem_588]
  exact witt_eq_lem_10 _ i

private theorem witt_subspace_eq_of_mvpoly_poly_lem_254 (f : MvPolynomial (Fin 2) K) :
    matrixLinearDef_654 p K r m (IsPolynomialRingsExistsPred102 p _ K f) = IsPolynomialRingsExistsPred102 p _ K (rename Sum.inl f) := by
  have key : (matrixLinearDef_654 p K r m).comp (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K) =
      (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearStruct354 r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow,
      ← witt_eq_lem_164 p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_598 (τ : MatrixLinearStruct354 r → ℝ) (γ : ℝ) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))
    (hP : P ∈ IsSubmoduleAbsLePred p _ K (fun i => τ (.inl i)) γ) : matrixLinearDef_654 p K r m P ∈ IsSubmoduleAbsLePred p _ K τ γ := by
  rw [witt_subspace_eq_lem_588]
  exact witt_subspace_mem_lem_462 (ω := τ) _ hP

end

theorem witt_subspace_eq_lem_1610 : IsMvpolyPolyPrimeMemPred4 := fun p _ K _ r m =>
  ⟨witt_subspace_mem_lem_598 p K r m, witt_subspace_eq_of_mvpoly_poly_lem_254 p K r m⟩

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
