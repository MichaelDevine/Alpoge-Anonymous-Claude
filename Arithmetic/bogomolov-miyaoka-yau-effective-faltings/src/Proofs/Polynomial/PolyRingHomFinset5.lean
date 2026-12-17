module
public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

noncomputable section

open Polynomial

namespace aux_sym_5167.aux_sym_3096

abbrev aux_sym_5642 (ι : Type) : Type := ι × ι × ι × ι

abbrev auxDef_58 (ι : Type) : Type := {v : Finset ι × ι × ι // v.2.1 ≠ v.2.2 ∧ v.2.1 ∈ v.1 ∧ v.2.2 ∈ v.1}

variable {ι : Type} [DecidableEq ι]

abbrev auxDef_4903 (Q : Set (aux_sym_5642 ι)) (v : auxDef_58 ι) : Prop := AuxNs150.AuxStruct121 Q v.1.1 v.1.2.1 v.1.2.2

abbrev polyDef_109 [Fintype ι] {R : Type} [CommRing R] (r : aux_sym_5642 ι → R) (v : auxDef_58 ι) : R[X] :=
  AuxNs150.auxDef_8968 r v.1.1 v.1.2.1 v.1.2.2

theorem eq_of_ring_hom_lem_299 [Fintype ι] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : aux_sym_5642 ι → R) (v : auxDef_58 ι) : polyDef_109 (fun q => f (r q)) v = (polyDef_109 r v).map f := by
  simp only [polyDef_109, AuxNs150.auxDef_8968, AuxNs150.polyFinsetDef_3, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem exists_of_finset_card_lem {Q : Set (aux_sym_5642 ι)} {A : Finset ι} {i : ι} (h : AuxNs150.AuxNs5212 Q A i) (hA : 2 ≤ A.card) :
    ∃ v, auxDef_4903 Q v := by
  cases h with
  | leaf => simp at hA
  | node _ _ _ hc _ _ _ => exact ⟨⟨(_, _, _), hc.1, hc.2.1, hc.2.2.1⟩, hc⟩

structure AuxStruct81 : Prop where
  fld_1780 : AuxNs150.wittLinearMapAlgHomDef
  fld_496 : AuxNs150.wittPrimeCoeffDef_18
  fld_1243 : AuxNs150.finsetDef_310
  fld_2588 : AuxNs150.finsetCardDef_54
  fld_684 : AuxNs150.logDef_56
  fld_1069 : AuxNs150.numberFieldPlaceIdealDef_11
  fld_2774 : AuxNs150.auxDef_3725

end aux_sym_5167.aux_sym_3096
