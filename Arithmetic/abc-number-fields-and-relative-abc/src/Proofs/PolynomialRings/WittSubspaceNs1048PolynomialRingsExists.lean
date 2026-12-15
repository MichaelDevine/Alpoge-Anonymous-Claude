module
public import Proofs.WittSubspace.WittSubspaceNs1048FacComputableAbsExists
public import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.MatrixLinear.WittSubspaceNs148ImageSuppEqZero

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open WittSubspaceNs148 in
theorem polynomial_rings_exists_lem_818 {c : ℕ → ℕ} (hc : WittWittStruct p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, ConvexMeasureConeNs4 p dep K π (prodDef_148 p dep c K) := by
  classical
  choose π₀ mvpoly_poly_coeff_eq_lem_106 matrix_linear_mem_lem_1702 using fun (N : ℝ) (hN : N ≤ p) => schemes_curves_exists_of_scheme_lem_6 (dep := dep) (K := K) hc hN
  have IsSumExistsPred28 : ∀ N hN τ γ, (IsSubmodulePrimeAbsLePred p dep K τ γ).map (π₀ N hN) = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred2 p dep K τ γ) := fun N hN τ γ => by
    simpa only [IsSubmodulePrimeAbsLePred, IsSubmoduleAbsLtPred2, prime_eq_lem_228, matrix_linear_eq_lem_4082, not_le] using mvpoly_poly_coeff_eq_lem_106 N hN fun w => γ ≤ sumDef_514 p dep τ w
  have hle : ∀ N hN τ γ, (IsSubmoduleAbsLePred6 p dep K τ γ).map (π₀ N hN) = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred6 p dep K τ γ) := fun N hN τ γ => by
    simpa only [IsSubmoduleAbsLePred6, IsSubmoduleAbsLtPred6, prime_eq_lem_228, matrix_linear_eq_lem_4082, not_le] using mvpoly_poly_coeff_eq_lem_106 N hN fun w => sumDef_514 p dep τ w ≤ γ
  have hlt : ∀ N hN, (IsSubmoduleAbsLtPred8 p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← matrix_linear_eq_zero_lem_1378]
    simpa only [IsSubmoduleAbsLtPred8, IsSubmoduleAbsLePred4, prime_eq_lem_228, matrix_linear_eq_lem_4082, not_lt] using mvpoly_poly_coeff_eq_lem_106 N hN fun w => sumDef_514 p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, witt_subspace_eq_lem_1602 hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact matrix_linear_eq_lem_578 _ (hlt N hN) ((IsSumExistsPred28 N hN 1 N).trans matrix_linear_eq_lem_5922)
  · exact matrix_linear_mem_lem_1702 N hN z _ _ (hle N hN _ θ)
  · exact IsSumExistsPred28 N hN τ γ

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
