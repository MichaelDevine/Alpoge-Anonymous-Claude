import Proofs.ConvexMeasure.ConvexMeasureNs1028CoreArithmeticNs1934
import Proofs.PolynomialRings.CoreArithmeticNs2476ConvexMeasureEq

set_option autoImplicit false
namespace ConvexMeasureNs208.CoreArithmeticNs2476

theorem core_arithmetic_eq_lem_6734 : ConvexMeasureNs208.ConvexMeasureNs1028.MvpolyPolyIdealStruct198 := fun _ k _ _ _ _ _ m J => by
  obtain ⟨G, f, h⟩ := deg_exists_of_mvpoly_poly_lem (k := k) m J ⊥
  exact ⟨f.toFinset, fun φ p q z => (h φ bot_le p q z).imp fun _ a => ⟨f.mem_toFinset.2 a.1, a.2⟩⟩

end ConvexMeasureNs208.CoreArithmeticNs2476
