import Proofs.CoreArithmetic.XCoreArithmeticNs1856
import Proofs.CoreArithmetic.JArtinGaloisLt
import Proofs.CoreArithmetic.ArtinGaloisNs896CoreArithmeticNs1144

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura
def X.IsCoreArithmeticEqPred1898 (F : ℕ → ℕ) (S : WittSubspaceNs1120) : Prop := ∀ D U₀ R, MatrixLinearNs1292.ArtinGaloisNs1640 R D U₀ → ArtinGaloisNs2270.PrimeStruct102 S D U₀ (F R)
theorem J.core_arithmetic_eq_lem_20892 {F : J.Sc} {S : WittSubspaceNs1120} (b : MatrixLinearNs1292.IsPrimeExistsPred156) (g : PolynomialRingsNs712 F) (n : ExplicitInequalities F S) (a : X.IsDiscrPrimeValExistsPred F S) (o : X.IsConvexMeasureEqPred224 F S) : X.IsCoreArithmeticEqPred1898 F S := fun D U₀ R h => by
  obtain ⟨r₀, l, _, r2, matrix_linear_le_lem_2338⟩ := b R D U₀ h
  obtain ⟨-, polynomial_rings_eq_lem_4466, E, ⟨s, -, p, al, -⟩, r, -, q⟩ := h
  have k := n.nm D 3 R s (J.norm_abs_le_lem_8 s.1)
  exact ⟨⟨polynomial_rings_eq_lem_4466, E, p, al, r, q⟩, J.matrix_linear_le_lem_4 (J.matrix_linear_le_lem_1994 s (J.core_arithmetic_le_lem_8 g R)), ⟨k.r, k.ζ⟩, a D R s ⟨E, p, al⟩, r₀, l.trans (J.core_arithmetic_le_lem_8 g R), _, r2, matrix_linear_le_lem_2338,
    o D R r₀ s ⟨E, p, al⟩ r2 l⟩
end PureShimuraBounds
