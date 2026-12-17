module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.Complex.ComplexEq2
public import Proofs.MvPolynomial.MvpolyMatrixDet166

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane

theorem aux_lem_24577 (hL : auxDef_3268) : zmodDef_293 := by
  intro p _ v τ
  rw [← hL τ]
  have hd := aux_ne_zero_lem_948 τ
  have hD : 1728 * complexDef_55 τ = complexDef_157 τ ^ 3 - complexDef_214 τ ^ 2 := by
    rw [complexDef_55]
    ring
  simp only [zmodComplexDef_17, aux_sym_4549]
  constructor
  · field_simp
    linear_combination (complexDef_157 τ ^ 2 * weierstrassZmodComplexDef p v τ ^ 2) * hD
  · field_simp
    linear_combination (complexDef_157 τ ^ 3 * complexDef_214 τ * weierstrassZmodComplexDef p v τ ^ 3) * hD

end AuxNs3019.AuxNs345
