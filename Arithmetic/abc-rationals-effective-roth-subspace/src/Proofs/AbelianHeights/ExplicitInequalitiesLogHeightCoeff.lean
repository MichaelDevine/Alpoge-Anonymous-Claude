import Proofs.AbelianHeights.HeightsProdEq206
import Mathlib.NumberTheory.Height.NumberField

section

namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsIntegerNs.ExplicitInequalities

open NumberField Height Module

namespace AbelianHeightsNs174

theorem log_height_coeff_prop_of_poly_lem {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have supp_deg_mem_lem : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [supp_deg_mem_lem, ← logHeight_comp_equiv Fin.revPerm]
  have matrix_linear_le_lem_796 : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm)
      0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (AbelianHeightsNs312.Heights.abelian_heights_eq_lem_3080 F _ matrix_linear_le_lem_796).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end AbelianHeightsNs174

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsIntegerNs.ExplicitInequalities
