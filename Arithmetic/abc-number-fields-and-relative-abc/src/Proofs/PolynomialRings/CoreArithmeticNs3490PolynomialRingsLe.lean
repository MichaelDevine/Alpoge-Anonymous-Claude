import Proofs.CoreArithmetic.CoreArithmeticNs3490PrimeExistsPred172

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148 Arithmetic2.AllDegreesForm MvPolynomial

theorem polynomial_rings_le_lem_892 (h1 : IsSubmodulePrimeAbsExistsPred) (h2 : WittSubspaceNs258) (h3 : IsPrimeEqPred20) : IsPrimeExistsPred172 := by
  intro p _ ι _ _ dep c hc
  choose π₀ mvpoly_poly_coeff_eq_lem_106 matrix_linear_mem_lem_1702 using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) c hc N hN
  have IsSumExistsPred28 : ∀ N hN τ γ, (IsSubmodulePrimeAbsLePred p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) τ γ).map (π₀ N hN) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) N (IsSubmoduleAbsLtPred2 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) τ γ) := fun N hN τ γ => by
    simpa only [IsSubmodulePrimeAbsLePred, IsSubmoduleAbsLtPred2, prime_eq_lem_228, matrix_linear_eq_lem_4082, not_le] using mvpoly_poly_coeff_eq_lem_106 N hN fun w => γ ≤ sumDef_514 p dep τ w
  have hle : ∀ N hN τ γ, (IsSubmoduleAbsLePred6 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) τ γ).map (π₀ N hN) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) N (IsSubmoduleAbsLtPred6 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) τ γ) := fun N hN τ γ => by
    simpa only [IsSubmoduleAbsLePred6, IsSubmoduleAbsLtPred6, prime_eq_lem_228, matrix_linear_eq_lem_4082, not_le] using mvpoly_poly_coeff_eq_lem_106 N hN fun w => sumDef_514 p dep τ w ≤ γ
  have hlt : ∀ N hN, (IsSubmoduleAbsLtPred8 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← matrix_linear_eq_zero_lem_1378]
    simpa only [IsSubmoduleAbsLtPred8, IsSubmoduleAbsLePred4, prime_eq_lem_228, matrix_linear_eq_lem_4082, not_lt] using mvpoly_poly_coeff_eq_lem_106 N hN fun w => sumDef_514 p dep 1 w < N
  have h_integral_hyp_32 : ∀ (y : ArtinGaloisNs1088 p ι (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) N hN (T : Finset ι) (θ : ℝ),
      ((IsSubmoduleAbsLePred6 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 T) θ).map
          (LinearMap.mulLeft (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (wittProdDef dep c (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) y))).map (π₀ N hN) =
        poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) N (submoduleDef_36 dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) y (wittSubspaceDef_564 T) θ) :=
    fun y N hN T θ => matrix_linear_mem_lem_1702 N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact matrix_linear_eq_lem_578 _ (hlt N hN) ((IsSumExistsPred28 N hN 1 N).trans matrix_linear_eq_lem_5922)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact h_integral_hyp_32 _ N hN T θ
  · simp only [dite_eq_left hN]
    exact IsSumExistsPred28 N hN τ γ
  · simp only [dite_eq_left hN]
    exact h_integral_hyp_32 y N hN T θ

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
