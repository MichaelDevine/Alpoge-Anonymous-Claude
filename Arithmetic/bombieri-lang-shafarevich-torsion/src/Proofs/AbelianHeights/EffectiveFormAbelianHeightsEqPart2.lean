import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.CoreArithmetic.CoreArithmeticNs1336CardLeMvpoly

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveForm

theorem abelian_heights_eq_lem_2484 : LogHeightFinrankLogStruct → LogHeightFinrankExpStruct := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := CoreArithmeticNs1336.abelian_heights_le_lem_14 hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := CoreArithmeticNs1336.card_le_of_mvpoly_poly_lem_20 K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986.trans e, polynomial_rings_eq_lem_4406⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end SmoothHypersurfaces.EffectiveForm
