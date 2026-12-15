import Proofs.CoreArithmetic.GCoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs16MatrixEq668

set_option autoImplicit false
namespace PureShimuraBounds.G
open PureShimura PureShimuraBounds.U.CoreArithmeticNs16

theorem polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218 := fun n L J _ J' m M R r θ' ζ k a b => by
  have h := artin_galois_mem_lem_216 L m
  obtain ⟨θ, p, q⟩ : ∃ θ, IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) (core_arithmetic_eq_of_matrix_lem_476 L J) θ M R ζ ∧
      artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) θ = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') θ' := by
    rw [← h, ← artin_galois_eq_lem_982 L m, ← artin_galois_eq_lem_1026 h]
    exact ⟨θ', (artin_galois_iff_lem_412 L).1 a, rfl⟩
  refine ⟨θ, (artin_galois_iff_lem_412 L).2 p, ?_⟩
  unfold IsMvpolyPolyPrimeSpectrumExistsPred2 Over CoreArithmeticNs2580 at b ⊢
  rwa [show cone_2 L J θ = cone_2 L J' θ' from q, ← h, ← artin_galois_eq_lem_1026 h, ← artin_galois_eq_lem_9002 h]

end PureShimuraBounds.G
