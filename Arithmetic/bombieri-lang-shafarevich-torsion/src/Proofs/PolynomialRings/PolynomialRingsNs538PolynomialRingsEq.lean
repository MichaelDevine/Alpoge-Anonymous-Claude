import Proofs.ArtinGalois.UniformBoundsSurjExistsPred12
import Proofs.PolynomialRings.PolynomialRingsNs538PolynomialRingsNs410
import Proofs.MatrixLinear.MatrixLinearNs2706IdealEqMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs2476CoreArithmeticEq

set_option autoImplicit false
namespace UniformBounds.PolynomialRingsNs538
open MvPolynomial

theorem polynomial_rings_eq_lem_1774 : UniformBounds.IsNcardExistsPred4 := by
  intro k _ _ _ N δ
  obtain ⟨B, hB⟩ := comp (k := k) (ι := Fin N) (ConvexMeasureNs208.MatrixLinearNs2706.core_arithmetic_lt_lem_330 ConvexMeasureNs208.CoreArithmeticNs2476.core_arithmetic_eq_lem_6734) δ
  refine ⟨B, ?_⟩
  rintro Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := hB Z fun x hx => e.ge fun A hA => hx A (hT A hA) fun y hy => e.le hy A hA
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩

end UniformBounds.PolynomialRingsNs538
