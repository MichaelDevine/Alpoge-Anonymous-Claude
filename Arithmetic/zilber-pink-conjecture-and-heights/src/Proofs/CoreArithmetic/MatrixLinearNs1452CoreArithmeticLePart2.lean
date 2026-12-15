import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticNs2060
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing PowerSeries
variable {Λ : ArtinGaloisFramesNs l}
theorem core_arithmetic_le_lem_4208 (reg : IsIdealExistsPred60) (σ : Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    MatrixLinearNs2206 H k ∧ CoreArithmeticNs654 H k ∧ ∀ Λ, IsIdealExistsPred48 H k Λ :=
  by
  obtain ⟨c, a, b⟩ := σ.core_arithmetic_le_lem_1712
  obtain ⟨d, _, e⟩ := reg n l H σ
  exact ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (MatrixLinearNs2.core_arithmetic_le_lem_408 (MatrixLinearNs2.polynomial_rings_le_lem_838 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : MatrixLinearNs2206 H k) (δ : CoreArithmeticNs654 H k)
include γ δ
variable [IsAlgClosed k] (polynomial_rings_eq_lem_3886 : IsIdealExistsPred48 H k Λ)
include polynomial_rings_eq_lem_3886
omit γ δ polynomial_rings_eq_lem_3886
end PureShimura.MatrixLinearNs1452
