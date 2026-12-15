import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodule

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66

theorem polynomial_rings_prop_lem_402 : IsSubmoduleMatrixPrimeExistsPred2 → WittSubspaceBoundedNs → WittSubspaceInductionNs → IsSubmodulePrimeCoeffLePred →
    IsWittSubmoduleMatrixNeZeroPred → IsWittSubspaceEqPred1000 := by
  intro hG h_le_hyp_2146 h_exists_hyp_44 h_step_hyp_37596 hSE val_fld_5846 h_ne_zero_hyp_538 h_mem_hyp_686 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ h_eq_hyp_7758 hB hQ h_step_hyp_7896 h_mem_hyp_2074 h_le_hyp_4390 hidx h_step_hyp_57022
  obtain ⟨G, h1, h2, h3, h4⟩ := hG h_ne_zero_hyp_538 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ h_le_hyp_4390 hidx
  rw [h1 ν]
  refine hSE val_fld_5846 p m c d K S ι κ η ν w 𝔅 k G h_mem_hyp_2074 ?_ h4
  refine h_step_hyp_37596 h_exists_hyp_44 h_mem_hyp_686 p m B d K _ ι (mvpolyPolySubmoduleDef_6 𝔅) G h_eq_hyp_7758 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine h_le_hyp_2146 p m B T K _ ι κ Q (ArtinGaloisNs1088.map C x) (wittMatrixDef_26 p m S ι κ) a k I ha h_step_hyp_7896 h_step_hyp_57022 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (mvpolyPolySubmoduleDef_6 𝔅).zero_mem)

end Arithmetic2.FixedDegree
