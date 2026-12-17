import Proofs.Finset.FinsetSumProdEq5
import Mathlib.NumberTheory.Height.NumberField

section

namespace aux_sym_4781.aux_sym_9190.AuxNs3432.AuxNs3439

open NumberField Height Module

namespace AuxNs2010

theorem coeff_sum_le_of_poly_lem_3 {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have aux_sym_2955 : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [aux_sym_2955, ← logHeight_comp_equiv Fin.revPerm]
  have aux_sym_3753 : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm)
      0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (AuxNs3654.AuxNs1028.aux_lem_31569 F _ aux_sym_3753).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end AuxNs2010

end aux_sym_4781.aux_sym_9190.AuxNs3432.AuxNs3439
