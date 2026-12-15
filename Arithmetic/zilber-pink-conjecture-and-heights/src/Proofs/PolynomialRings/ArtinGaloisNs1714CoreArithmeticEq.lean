import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.ArtinGalois.BMatrixLinearNs1568

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

open Filter Topology MvPolynomial ArtinGaloisNs1714.B
open TensorLiouvilleNs66.Z (CombinatoricsGraphNs1064 ArtinGaloisStruct74)

noncomputable section

theorem core_arithmetic_eq_lem_12058 : ArtinGaloisStruct224 → IsMvpolyPolyIffPred12 → IsPolynomialRingsEqPred1598 := by
  intro hE hΦ
  unfold IsPolynomialRingsEqPred1598
  intro n k x J T1 I hP
  classical
  obtain ⟨z, core_arithmetic_eq_of_has_deriv_lem, hj, hrel, hcst, h_step_hyp_7210⟩ := mvpoly_poly_iff_lem_100 hΦ k x J T1 I hP
  choose! o c0 c1 c2 matrix_linear_eq_lem_12938 ho hmo using h_step_hyp_7210
  have hdom : IsDomain CombinatoricsGraphNs1064 := TensorLiouvilleNs66.Z.ComplexAnalyticNs184.complex_analytic_eq_lem_368
  have h_step_hyp_38544 : TensorLiouvilleNs66.Z.IsArtinGaloisExistsPred388 := TensorLiouvilleNs66.Z.ComplexAnalyticNs184.complex_analytic_eq_lem_936
  obtain ⟨CoreArithmeticNs646, hD0, det_exists_lem_30⟩ := @h_step_hyp_38544 hdom
  obtain ⟨s0⟩ : Nonempty ArtinGaloisStruct74 := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let matrixLinearDef_1624 : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, matrix_linear_eq_lem_12938 i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs1568 n) Empty (artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624)
    (fun j => CoreArithmeticNs646 (artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j)) Empty.elim hP.card_le_of_mvpoly_poly_lem_20 fun G hG => by rw [← deriv_sum_eq_of_mvpoly_poly_lem_140 CoreArithmeticNs646 _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing CombinatoricsGraphNs1064) = artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j := fun j => (hy j).1
  have val_fld_1682 : ∀ j, (l' j : FractionRing CombinatoricsGraphNs1064) = CoreArithmeticNs646 (artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (IsArtinGaloisLtPred72 q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (artin_galois_iff_of_mvpoly_poly_lem_40 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨artin_galois_prop_lem_1650 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 CoreArithmeticNs646 hD0 φ D y' l' hy1 val_fld_1682 hD s0 i, (artin_galois_prop_lem_1466 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 CoreArithmeticNs646 det_exists_lem_30 φ D y' l' val_fld_1682 hD i).trans (hcst i),
        artin_galois_eq_zero_lem_262 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 CoreArithmeticNs646 φ D y' l' val_fld_1682 hD i, fun hi =>
          ⟨ho i hi, artin_galois_prop_lem_904 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end ArtinGaloisNs1714
