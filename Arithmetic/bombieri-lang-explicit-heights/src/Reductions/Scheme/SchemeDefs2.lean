import Mathlib
import Reductions.Scheme.SchemeSheafList16

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxNs6239 {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} {aux_sym_1632 : V ⟶ Spec (CommRingCat.of k)}
    (G : AuxNs5119 k Y aux_sym_9633) (H : AuxNs5119 k V aux_sym_1632) (u : V ⟶ Y) (y : ↥V) where
  func : Γ(H.aux_sym_2645, ⊤)
  mem_domain : y ∈ (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func)
  aux_sym_2645 : Scheme.{u}
  aux_sym_4708 : aux_sym_2645 ⟶ Spec (CommRingCat.of k)
  fld_1579 : AlgebraicGeometry.IsAffine aux_sym_2645
  fld_1095 : AlgebraicGeometry.Smooth aux_sym_4708
  fld_1483 : AlgebraicGeometry.LocallyOfFiniteType aux_sym_4708
  fld_2624 : AlgebraicGeometry.QuasiCompact aux_sym_4708
  fld_1552 : aux_sym_2645 ⟶ G.aux_sym_2645
  fld_145 : AlgebraicGeometry.Smooth fld_1552
  comp_eq : fld_1552 ≫ G.aux_sym_4708 = aux_sym_4708
  aux_sym_8220 : (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).toScheme ⟶ aux_sym_2645
  fld_2474 : AlgebraicGeometry.IsClosedImmersion aux_sym_8220
  isPullback :
    CategoryTheory.IsPullback aux_sym_8220 ((H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).ι ≫ u) fld_1552
      G.emb

namespace AuxNs6239

variable {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} {aux_sym_1632 : V ⟶ Spec (CommRingCat.of k)}
  {G : AuxNs5119 k Y aux_sym_9633} {H : AuxNs5119 k V aux_sym_1632} {u : V ⟶ Y} {y : ↥V}

abbrev auxDef_10777 (C : AuxNs6239 G H u y) : V.Opens :=
  H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen C.func

instance h_step_45484 (C : AuxNs6239 G H u y) :
    AlgebraicGeometry.IsAffine C.aux_sym_2645 := C.fld_1579

instance h_step_17763 (C : AuxNs6239 G H u y) :
    AlgebraicGeometry.Smooth C.aux_sym_4708 := C.fld_1095

instance h_step_50418 (C : AuxNs6239 G H u y) :
    AlgebraicGeometry.LocallyOfFiniteType C.aux_sym_4708 :=
  C.fld_1483

instance h_step_35569 (C : AuxNs6239 G H u y) :
    AlgebraicGeometry.QuasiCompact C.aux_sym_4708 := C.fld_2624

instance h_step_56191 (C : AuxNs6239 G H u y) :
    AlgebraicGeometry.Smooth C.fld_1552 := C.fld_145

instance h_step_33584 (C : AuxNs6239 G H u y) :
    AlgebraicGeometry.IsClosedImmersion C.aux_sym_8220 := C.fld_2474

theorem aux_lem_11192 [AlgebraicGeometry.IsAffine V]
    (C : AuxNs6239 G H u y) :
    AlgebraicGeometry.IsAffineOpen C.auxDef_10777 := by
  show AlgebraicGeometry.IsAffineOpen (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen C.func)
  have h : (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen C.func) = V.basicOpen (H.emb.app ⊤ C.func) :=
    Scheme.preimage_basicOpen H.emb C.func
  rw [h]
  exact (isAffineOpen_top V).basicOpen _

theorem aux_lem_8748 (C : AuxNs6239 G H u y) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict H.emb (H.aux_sym_2645.basicOpen C.func))
      C.auxDef_10777.ι (H.aux_sym_2645.basicOpen C.func).ι H.emb :=
  AlgebraicGeometry.isPullback_morphismRestrict H.emb (H.aux_sym_2645.basicOpen C.func)

end AuxNs6239

end AuxNs6572

end
