module

public import Proofs.Measure.MeasureMatrixZmod
public import Proofs.General.AuxModule56
import Proofs.Measure.MeasurePolyFilter3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem aux_sym_279.eq_of_finset_lem_179 (A : aux_sym_279) {k} (E E' E'' : aux_sym_10033.AuxStruct29 A.M k) (I I' : Finset aux_sym_247) (hI : Disjoint I I')
    (h : ∀ v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).aux_sym_347 p = (E.h A.mass).aux_sym_347 p ⊞₂ (E'.h A.mass).aux_sym_347 p :=
  aux_sym_10033.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp

end aux_sym_4249
