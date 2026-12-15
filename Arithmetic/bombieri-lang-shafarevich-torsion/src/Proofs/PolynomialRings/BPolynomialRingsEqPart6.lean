import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.MatrixLinear.SchemesCurvesNs34CoreArithmeticNs2062

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.B

theorem polynomial_rings_eq_lem_7344 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 := fun o N c d J _ => by
  obtain ⟨T, a, B, e, b, h⟩ := SchemesCurvesNs34.ideal_exists_of_prime_lem o.toCoreArithmeticNs14.toCoreArithmeticStruct302 N c d J
  have v : ∀ {A : Type} [CommRing A] (G : J → CombinatoricsGraphNs8 N A) (w : SchemesCurvesNs34.U J N d), mvpolyPolyCoeffDef_14 G (rename (fun u => (u.1, u.2.1)) w) = SchemesCurvesNs34.coreArithmeticDef_62 d G w := fun G w => eval₂_rename _ _ _ _
  refine ⟨⟨T.card, fun l => rename (fun u => (u.1, u.2.1)) (T.equivFin.symm l).1, fun L _ O G g => (a L O G g).trans (and_congr_right' ?_), B, e, b, fun l G R g r u x m n => ?_⟩⟩
  · simp only [v]
    exact T.equivFin.symm.surjective.exists
  rw [v]
  exact h _ G R g r u x m n

end ProjectiveVarieties.B
