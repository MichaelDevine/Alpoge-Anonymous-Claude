module
public import Proofs.CoreArithmetic.MatrixLinearNs12ProdAbsSum
public import Proofs.CoreArithmetic.TensorLiouvilleTellNsCoreArithmeticEq
public import Proofs.CoreArithmetic.ArtinGaloisNs1686CoreArithmeticEq
public import Proofs.CoreArithmetic.MatrixLinearNs2264CoreArithmeticEq

@[expose] public section

namespace Arithmetic2.V

theorem PolynomialRingsNs52.mono {𝒟 h_step_hyp_48896 : Set ℕ} (h : PolynomialRingsNs52 𝒟) (sub : h_step_hyp_48896 ⊆ 𝒟) : PolynomialRingsNs52 h_step_hyp_48896 := fun X hs B _ ξ h₀ h₁ =>
  let ⟨S, G, hS, hG, hT, H⟩ := h X hs B ξ h₀ h₁
  ⟨S, G, hS, hG, hT, fun δ hδ C => let ⟨e, he⟩ := H δ hδ C; ⟨e, fun d hd => he d (sub hd)⟩⟩

namespace MatrixLinearNs1664

theorem core_arithmetic_eq_lem_2876 (gate : PolynomialRingsNs52 {1}) : IsMatrixLinearEqPred282 :=
  MatrixLinearNs12.core_arithmetic_eq_lem_2876 MatrixLinearNs2264.core_arithmetic_eq_lem_11112
    (ArtinGaloisNs1686.core_arithmetic_eq_lem_2074 MatrixLinearNs12.prime_abs_eq_lem.2.2 (WittSubspaceNs58.tensor_liouville_iff_of_ideal_lem.2.2 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 gate))

theorem core_arithmetic_eq_lem_2040 (gate : PolynomialRingsNs52 {1}) : AbcStatement.IsAbelianHeightsExistsPred258 := TensorLiouvilleTellNs.core_arithmetic_eq_lem_11224 (core_arithmetic_eq_lem_2876 gate)

end MatrixLinearNs1664
end Arithmetic2.V
