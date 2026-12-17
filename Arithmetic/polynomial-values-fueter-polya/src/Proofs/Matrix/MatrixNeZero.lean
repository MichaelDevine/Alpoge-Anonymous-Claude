module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Weierstrass.WeierstrassComplexNeZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem aux_ne_zero_lem_40 (hF : weierstrassComplexDef_18) (τ : ℍ) : complexDef_55 τ ≠ 0 := by
  have h : complexDef_55 τ = complexDef_31 (aux_sym_2315 τ) := by
    simp only [complexDef_55, complexDef_157, complexDef_214, complexDef_31]
    ring
  rw [h]
  exact (aux_lem_25180 hF (aux_sym_2315 τ)).1

end AuxNs3019
