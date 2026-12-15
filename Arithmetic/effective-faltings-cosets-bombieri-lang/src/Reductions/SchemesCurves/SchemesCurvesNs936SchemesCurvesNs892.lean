import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs892 {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} {polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k)}
    (G : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (H : SchemesCurvesNs736 k V polynomial_rings_eq_lem_934) (u : V ⟶ Y) (y : ↥V) where
  func : Γ(H.schemeDef_56, ⊤)
  mem_domain : y ∈ (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func)
  schemeDef_56 : Scheme.{u}
  idealSchemeDef_48 : schemeDef_56 ⟶ Spec (CommRingCat.of k)
  val_fld_3576 : AlgebraicGeometry.IsAffine schemeDef_56
  val_fld_2460 : AlgebraicGeometry.Smooth idealSchemeDef_48
  val_fld_3324 : AlgebraicGeometry.LocallyOfFiniteType idealSchemeDef_48
  val_fld_5944 : AlgebraicGeometry.QuasiCompact idealSchemeDef_48
  val_fld_3492 : schemeDef_56 ⟶ G.schemeDef_56
  val_fld_310 : AlgebraicGeometry.Smooth val_fld_3492
  comp_eq : val_fld_3492 ≫ G.idealSchemeDef_48 = idealSchemeDef_48
  core_arithmetic_eq_lem_19028 : (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).toScheme ⟶ schemeDef_56
  closed_fld_14 : AlgebraicGeometry.IsClosedImmersion core_arithmetic_eq_lem_19028
  isPullback :
    CategoryTheory.IsPullback core_arithmetic_eq_lem_19028 ((H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).ι ≫ u) val_fld_3492
      G.emb

namespace SchemesCurvesNs892

variable {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} {polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k)}
  {G : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492} {H : SchemesCurvesNs736 k V polynomial_rings_eq_lem_934} {u : V ⟶ Y} {y : ↥V}

abbrev matrixDef_746 (C : SchemesCurvesNs892 G H u y) : V.Opens :=
  H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen C.func

instance h_step_hyp_51368 (C : SchemesCurvesNs892 G H u y) :
    AlgebraicGeometry.IsAffine C.schemeDef_56 := C.val_fld_3576

instance h_step_hyp_20074 (C : SchemesCurvesNs892 G H u y) :
    AlgebraicGeometry.Smooth C.idealSchemeDef_48 := C.val_fld_2460

instance h_step_hyp_56962 (C : SchemesCurvesNs892 G H u y) :
    AlgebraicGeometry.LocallyOfFiniteType C.idealSchemeDef_48 :=
  C.val_fld_3324

instance h_step_hyp_40292 (C : SchemesCurvesNs892 G H u y) :
    AlgebraicGeometry.QuasiCompact C.idealSchemeDef_48 := C.val_fld_5944

instance h_step_hyp_63456 (C : SchemesCurvesNs892 G H u y) :
    AlgebraicGeometry.Smooth C.val_fld_3492 := C.val_fld_310

instance h_step_hyp_38034 (C : SchemesCurvesNs892 G H u y) :
    AlgebraicGeometry.IsClosedImmersion C.core_arithmetic_eq_lem_19028 := C.closed_fld_14

theorem schemes_curves_prop_lem_528 [AlgebraicGeometry.IsAffine V]
    (C : SchemesCurvesNs892 G H u y) :
    AlgebraicGeometry.IsAffineOpen C.matrixDef_746 := by
  show AlgebraicGeometry.IsAffineOpen (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen C.func)
  have h : (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen C.func) = V.basicOpen (H.emb.app ⊤ C.func) :=
    Scheme.preimage_basicOpen H.emb C.func
  rw [h]
  exact (isAffineOpen_top V).basicOpen _

theorem schemes_curves_prop_lem_410 (C : SchemesCurvesNs892 G H u y) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict H.emb (H.schemeDef_56.basicOpen C.func))
      C.matrixDef_746.ι (H.schemeDef_56.basicOpen C.func).ι H.emb :=
  AlgebraicGeometry.isPullback_morphismRestrict H.emb (H.schemeDef_56.basicOpen C.func)

end SchemesCurvesNs892

end SchemesCurvesNs936

end
