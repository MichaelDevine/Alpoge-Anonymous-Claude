import Proofs.ComplexAnalytic.MixedShimuraMatrixLinearEq
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura CoreArithmeticNs3622 OptimalSubvarieties

theorem polynomial_rings_eq_of_mvpoly_poly_lem_692 : IsComplexAnalyticEqPred196 := by
  intro co matrix_linear_eventually_lem_124 wz ar em mvpolyPolyDef_182 _ _ IsNormAbsLtPred S sp polynomial_rings_eq_lem_3548 g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (wz S g) (ar S g)) (em S g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (IsNormAbsLtPred g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (sp g) (polynomial_rings_eq_lem_3548 g)))) ?_
  rintro M M0 ⟨⟨⟨wz, ar⟩, em⟩, ⟨mvpolyPolyDef_182, IsNormAbsLtPred⟩, sp, polynomial_rings_eq_lem_3548⟩ r 𝔲 𝒟 h3 B
  have f : ∀ a : MatrixLinearNs1568 g M, Nonempty (CoreArithmeticNs1898 S a) := fun a => by
    have b := ((S.C a.B.D).base M M0 h3).1
    obtain ⟨𝒯, m⟩ := (mvpolyPolyDef_182 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
    obtain ⟨ζ, z, s⟩ := sp a.r a.𝔲 a.𝒟 h3 a.B
    exact ⟨⟨𝒯, ζ, m, s, z, IsNormAbsLtPred a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, polynomial_rings_eq_lem_3548 a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
  exact matrix_linear_eventually_lem_124 _ (fun a => (f a).some.coreArithmeticDef_62) ⟨r, 𝔲, 𝒟, B⟩ (co _ _ fun a => ⟨wz h3 _ a, ar h3 _ a⟩) (em h3 _ _)
end MixedShimura
