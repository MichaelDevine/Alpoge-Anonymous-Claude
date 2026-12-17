import Proofs.MvPolynomial.MvpolyPoly2
import Proofs.NumberField.NumberFieldMvpolyPolyLe17
import Proofs.NumberField.NumberFieldPolyMatrixNeZero6
import Proofs.Polynomial.PolyFinrankLinIndepEq
import Proofs.WittVector.WittNumberFieldMvpoly5
import Proofs.NumberField.NumberFieldMvpolyPoly10
import Proofs.WittVector.WittNumberFieldMvpoly6
import Proofs.General.AuxLeLemmas7
import Proofs.Polynomial.PolyRingHomCoeff

namespace aux_sym_5167.D

theorem aux_lem_17539 {cm aux_sym_8218 cg ci : ℕ → ℕ → ℕ → ℕ} (hm : numberFieldPlaceMvpolyDef_15 cm) (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218)
    (hg : numberFieldMatrixFinrankDef → mvpolyPolyRingHomDef_10 → numberFieldMvpolyPolyDef_12 auxDef_8448 → wittNumberFieldMvpolyDef_18 cg) (hi : wittNumberFieldMvpolyDef ci) :
    wittNumberFieldMvpolyDef_13 (auxDef_4765 (auxDef_7748 cm aux_sym_8218) (auxDef_9253 cg ci) (auxDef_10293 auxDef_8448)) :=
  aux_lem_22041 (hm := hm) (hq := hq) (hr := aux_lem_6817) (hs := aux_lem_23721)
    (h_step_48525 := fun hm hq => aux_lem_22356 hm hq) (h2 := aux_lem_29023) (hk := aux_lem_23543)
    (hg := hg) (hw := aux_lem_7209) (hi := fun _ _ _ _ _ => hi)
    (h_step_54981 := fun hg hi => aux_lem_9876 hg hi) (h4 := aux_lem_18021 _ _ _)
    (h_step_5302 := fun hr hs => aux_lem_5756 hr hs)

end aux_sym_5167.D
