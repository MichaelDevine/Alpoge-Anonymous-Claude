import Proofs.PolynomialRings.PolynomialRingsNs632PolyAbsLe
import Proofs.MatrixLinear.MatrixLinearNs1370NatDegLe
import Proofs.MatrixLinear.CoreArithmeticNs2084MatrixLinearNs1586

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
open PureShimuraBounds.CoreArithmeticNs3752 PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs632
theorem core_arithmetic_eq_lem_22616 [Sc] (pos : MatrixStruct18) (D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀) (d : CoreArithmeticNs3740.ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀) :
    PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (MatrixLinearNs2588 ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀) (convex_measure_le_lem_54 8) CoreArithmeticNs3500 fun η => η > 0 ∧ IsNatDegLePred24 ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ η :=
  .up (.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 9) (matrix_linear_eq_lem_4902 pos _ _ _ _ _ _ _ _ _ d) fun R b ⟨⟨⟨s1, _⟩, s2, witt_subspace_eq_lem_2272⟩, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898, val_mem_lem_44, _, h_eq_hyp_2210⟩ =>
    have g := matrix_linear_lt_lem_316 _ _ _ _ _ _ _ pos artin_galois_eq_lem_7656 (PureShimuraBounds.MatrixLinearNs310.CoreArithmeticNs2084.IsConvexMeasureLePred artin_galois_eq_lem_7656) b (idealIdealDef s1) witt_subspace_eq_lem_3180 (poly_le_lem_50.1 s2) (by
      rintro (⟨i, a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨i, a, b, _⟩ | ⟨i, a, b, _⟩)
      exacts [poly_abs_le_lem_10 (witt_subspace_le_lem_560 i a b), poly_abs_le_lem_10 (core_arithmetic_eq_lem_5898 a b), poly_abs_le_lem_10 (val_mem_lem_44 a b), poly_abs_le_lem_10 (witt_subspace_eq_lem_2272 i a b), poly_abs_le_lem_10 (h_eq_hyp_2210 i a b)]) d
    ⟨_, ((congrArg abs (inv_inv _)).trans (Nat.abs_cast _)).le, inv_pos.2 (Nat.cast_pos.2 g.1), g.2⟩)
end PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
