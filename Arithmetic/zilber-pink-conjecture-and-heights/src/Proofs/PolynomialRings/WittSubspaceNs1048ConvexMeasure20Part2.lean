module
public import Proofs.ArtinGalois.WittSubspaceNs1048FacComputableAbsExists
public import Proofs.MatrixLinear.WittSubspaceNs1048CountNormLt
import Proofs.WittSubspace.WittSubspaceNs586LinIndepExistsPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem convex_measure_prop_lem_20 {c : ℕ → ℕ} (hc : WittWittStruct p c) {K : Type} [Field K] [CharP K p] [Infinite K]
    {E : Type} [Ring E] [Algebra K E] (D : ℕ) {t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E} (ht : MatrixLinearCommNs p K t)
    (h_eq_hyp_4572 : ∀ I (β : ConvexMeasureNs106 dep), p ^ (D + β.1.2 + 1) ≤ absDef_436 p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (prodDef_148 p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, matrix_linear_eq_lem_10524, core_arithmetic_eq_lem_15176⟩ := ht.matrix_linear_eq_of_inj_coeff_lem
  obtain ⟨n, M, hb, hM, zmodDef_48⟩ := WittSubspaceNs586.core_arithmetic_ne_zero_lem_424 hc ht h_eq_hyp_4572 hf hT matrix_linear_eq_lem_10524 core_arithmetic_eq_lem_15176
  obtain ⟨M', ν, g⟩ := hb.witt_subspace_exists_lem_112 hc
  exact ⟨_, _, WittSubspaceNs586.witt_subspace_eq_of_witt_prod_lem hc hb g hM zmodDef_48⟩
end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
