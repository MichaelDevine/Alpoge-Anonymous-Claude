module

public import Proofs.NumberField.NumberFieldMvpolyPoly91
public import Proofs.MvPolynomial.MvpolyRingHomEval3

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open MvPolynomial AuxNs5658 AuxNs477

theorem aux_lem_4917 : auxDef_742 := by
  intro F _ d f β i hd h
  have hpos : d ^ i ≠ 0 := pow_ne_zero _ (by omega)
  have hc := aux_lem_17584 f β i
  rw [h, isCoprime_zero_left] at hc
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hc
  have hA : aux_sym_8476 (f.mvpolyDef_14 i 0) = Polynomial.C β * aux_sym_8476 (f.mvpolyDef_14 i 1) := by
    rw [← sub_eq_zero, ← h]
    simp [aux_sym_8476, mvpolyDef_230, Polynomial.C_eq_algebraMap]
  have h1 : eval ![1, 0] (f.mvpolyDef_14 i 1) = 0 := by
    rw [← coeff_eval_eq_of_mvpoly_lem_5 (aux_lem_5505 f i 1), ← hr,
      Polynomial.coeff_C_of_ne_zero hpos]
  have h0 : eval ![1, 0] (f.mvpolyDef_14 i 0) = 0 := by
    rw [← coeff_eval_eq_of_mvpoly_lem_5 (aux_lem_5505 f i 0), hA, ← hr,
      ← Polynomial.C_mul, Polynomial.coeff_C_of_ne_zero hpos]
  have hx : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
  apply f.aux_ne_zero_lem_448 hx i
  rw [aux_lem_27774]
  funext e
  fin_cases e <;> simp [h0, h1]

end AuxNs3019.AuxNs1893
