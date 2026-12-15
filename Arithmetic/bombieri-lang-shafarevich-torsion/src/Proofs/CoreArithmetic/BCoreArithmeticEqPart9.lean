import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.MatrixLinear.CoreArithmeticNs2932MatrixLinearNs2764

set_option autoImplicit false
namespace ProjectiveVarieties.B
theorem core_arithmetic_eq_lem_18444 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → IsAbelianHeightsExistsPred20 := by
  intro o convexMeasureDef_662 pb N n d A E J _ _ _ _ _ _ _ G hG
  have : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  obtain ⟨u, u0, hu⟩ := o.val_fld_6188 N n d 0 0 A E J G hG
  by_cases c : IsMatrixLinearExistsPred82 n d 0 0 (complexAnalyticDef_134 (algebraMap A E) G) → (IsAbsExistsPred10 (gen (complexAnalyticDef_134 (algebraMap E (AlgebraicClosure E)) (complexAnalyticDef_134 (algebraMap A E) G)))).IsPrime
  · exact ⟨u, u0, fun L _ φ p _ g => ⟨hu L φ p g.1, pb N n d E J _ (hu L φ p g.1) (c (hu L φ p g.1))⟩⟩
  obtain ⟨f, polynomial_rings_exists_of_coeff_lem_6⟩ := Classical.not_imp.1 c
  obtain ⟨f1, f2, -⟩ := ((o.gen N E J _).2.2.2 _ (algebraMap E (AlgebraicClosure E))).2.2.2 n d 0 0 f
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := CoreArithmeticNs2932.convexMeasureDef_102 (CoreArithmeticNs2932.matrix_linear_prop_of_prime_lem ((o.gen N _ J _).2.1 (fun _ => d) f1).2.1
    (fun q h => o.radical N _ _ J _ f2 q _ (RingHom.id _) h) polynomial_rings_exists_of_coeff_lem_6)
  refine ⟨v, v0, fun L _ φ p _ g => ?_⟩
  obtain ⟨g1, R, _, _, x, g2, -, coreArithmeticDef_2204, -⟩ := g
  obtain ⟨⟨R', _, _, j, l⟩, k⟩ := (convexMeasureDef_662 N d L R J _ x g1.1 g2).2.2.2 _ (algebraMap L (AlgebraicClosure L))
  exact (CoreArithmeticNs2932.matrix_linear_not_lem (k R' j coreArithmeticDef_2204 l).1.1.2 (core_arithmetic_eq_lem_15176 L φ p)).elim
end ProjectiveVarieties.B
