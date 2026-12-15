module
public import Proofs.ArtinGalois.WittSubspaceNs1048FacComputableAbsExists
public import Proofs.MatrixLinear.WittSubspaceNs1048CountNormLt
import Proofs.MatrixLinear.WittSubspaceNs148ImageSuppEqZeroPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open WittSubspaceNs148 in
theorem polynomial_rings_exists_lem_818 {c : ℕ → ℕ} (hc : WittWittStruct p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, ConvexMeasureConeNs4 p dep K π (prodDef_148 p dep c K) := by
  choose π hS matrix_linear_mem_lem_1702 using fun (N : ℝ) (hN : N ≤ p) => schemes_curves_exists_of_scheme_lem_6 (dep := dep) (K := K) hc hN
  have hb : ∀ N hN τ (P : ℝ → Prop),
      (restrictSupport K {a : CombinatoricsGraphNs4 dep | P (matrixLinearDef_1512 p τ a)}).map (π N hN) =
        poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (restrictSupport K {a : CombinatoricsGraphNs4 dep | ¬ P (deg_ne_lem p τ a)}) := fun N hN τ P => by
    simpa only [prime_eq_lem_228, matrix_linear_eq_lem_4082] using hS N hN fun w => P (sumDef_514 p dep τ w)
  have IsSumExistsPred28 : ∀ N hN τ γ, (IsSubmodulePrimeAbsLePred p dep K τ γ).map (π N hN) = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred2 p dep K τ γ) :=
    fun N hN τ γ => by simpa only [IsSubmodulePrimeAbsLePred, IsSubmoduleAbsLtPred2, not_le] using hb N hN τ (γ ≤ ·)
  have htop : ∀ N hN, (IsSubmoduleAbsLtPred8 p dep K 1 N).map (π N hN) = ⊤ := fun N hN => by
    rw [← matrix_linear_eq_zero_lem_1378]; simpa only [IsSubmoduleAbsLtPred8, IsSubmoduleAbsLePred4, not_lt] using hb N hN 1 (· < N)
  refine ⟨fun N => if hN : N ≤ p then π N hN else 0, fun N hN => ?_, fun N hN => ?_,
    witt_subspace_eq_lem_1602 hc.zero, fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;>
    simp only [dif_pos hN]
  · exact LinearMap.range_eq_top.1 (top_unique ((htop N hN).symm.trans_le LinearMap.map_le_range))
  · exact matrix_linear_eq_lem_578 _ (htop N hN) ((IsSumExistsPred28 N hN 1 N).trans matrix_linear_eq_lem_5922)
  · exact matrix_linear_mem_lem_1702 N hN z _ _ (by simpa only [IsSubmoduleAbsLePred6, IsSubmoduleAbsLtPred6, not_le] using hb N hN _ (· ≤ θ))
  · exact IsSumExistsPred28 N hN τ γ

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
