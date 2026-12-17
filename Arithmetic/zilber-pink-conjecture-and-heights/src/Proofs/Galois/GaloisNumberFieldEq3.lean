module
public import Proofs.Measure.MeasureIntegralGalois19
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.Galois.GaloisNumberFieldFinrankEq10
public import Proofs.Galois.GaloisNumberFieldPlaceLe15
public import Proofs.Matrix.MatrixIdealEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

theorem eq_of_galois_number_field_lem_3 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : aux_sym_279) (deg : AuxNs273 A)
    (aux_sym_8186 : deg.aux_decl_646 2000) (exact : auxDef_3585 A) (frob : matrixDef_145 A) (input : galoisNumberFieldMatrixDef_2) :
    ∃ h : AuxStruct6 L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨E, hA, aux_sym_8921⟩ := Ext.aux_eq_lem_10308 L A deg aux_sym_8186 exact frob input
  refine ⟨{ toExt := E
            aux_sym_7739 := E.auxDef_10492
            res := E.auxDef_3202
            aux_sym_5909 := ?_
            aux_sym_2198 := fun p => (E.auxDef_2064 p).a
            aux_sym_8677 := ?_
            aux_sym_10596 := ?_
            fld_2476 := ?_
            aux_sym_10848 := fun P s hs {_ _} _ _ t S => E.sum_le_of_matrix_finset_lem_2 P s hs t S }, hA, aux_sym_8921⟩
  · intro p κ _ _ S
    exact E.eq_of_ring_hom_lem_191 p.1.ι _ _ S
  · intro p g κ _ S
    exact E.eq_of_ideal_card_lem_2 p (E.auxDef_2064 p).aux_sym_10660 (E.auxDef_2064 p).ε (E.auxDef_2064 p).hε (E.auxDef_2064 p).aux_sym_3785 (E.auxDef_2064 p).hε0
      (E.auxDef_2064 p).hu (E.auxDef_2064 p).hu' (E.auxDef_2064 p).hcard (E.auxDef_2064 p).a (E.auxDef_2064 p).ha g S
  · intro p g κ κ' _ _ t S hS
    exact AuxNs521.aux_sym_10596 (E.auxDef_2064 p).aux_sym_10660 (E.A.aux_sym_2198 p.1.P) (E.auxDef_2064 p).a (E.auxDef_2064 p).ha g t S hS
  · intro p U hU U' hU'
    exact E.eq_of_ideal_card_lem_4 p (E.auxDef_2064 p).aux_sym_10660 (E.auxDef_2064 p).ε (E.auxDef_2064 p).hε (E.auxDef_2064 p).aux_sym_3785 (E.auxDef_2064 p).hε0
      (E.auxDef_2064 p).hu (E.auxDef_2064 p).hu' (E.auxDef_2064 p).hcard U U' hU hU'

end aux_sym_9833.Field
