import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs374 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] : Type (u + 1) where
  polynomial_rings_exists_of_poly_inj_lem : IdealSchemeStruct58.{u}
  dim : ℕ
  emb : Y ⟶ schemeDef_222 k (ULift.{u} (Fin dim))
  closed_fld_4 : AlgebraicGeometry.IsClosedImmersion emb
  val_fld_4338 : SchemesCurvesNs420 (Scheme.Hom.ker emb)
  val_fld_658 : emb ≫ schemesCurvesDef_584 k (ULift.{u} (Fin dim)) = polynomial_rings_eq_lem_6492
  val_fld_348 : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u} (Fin dim)))
  val_fld_3826 : SchemesCurvesNs108 (schemesCurvesDef_584 k (ULift.{u} (Fin dim)))
      ([] : List (schemeDef_222 k (ULift.{u} (Fin dim))).IdealSheafData)

namespace SchemesCurvesNs374

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)

abbrev schemeDef_56 : Scheme.{u} := schemeDef_222 k (ULift.{u} (Fin S.dim))

abbrev idealSchemeDef_48 : S.schemeDef_56 ⟶ Spec (CommRingCat.of k) :=
  schemesCurvesDef_584 k (ULift.{u} (Fin S.dim))

def idealSchemeDef_8 : SchemesCurvesNs226 S.idealSchemeDef_48 (Scheme.Hom.ker S.emb)
    ([] : List S.schemeDef_56.IdealSheafData) :=
  haveI := S.val_fld_348
  S.polynomial_rings_exists_of_poly_inj_lem k S.schemeDef_56 S.idealSchemeDef_48 (Scheme.Hom.ker S.emb) S.val_fld_4338 []
    S.val_fld_3826

def schemesCurvesDef_470 : SchemesCurvesNs174 S.schemeDef_56 := S.idealSchemeDef_8.toSchemesCurvesNs174

abbrev mvpolyPolySuppDef : ℕ := S.schemesCurvesDef_470.length

abbrev artinGaloisDef_40 (i : ℕ) : Scheme.{u} := S.schemesCurvesDef_470.IsAbsEqPred4 i

abbrev idealDef_10 (i : ℕ) : S.artinGaloisDef_40 (i + 1) ⟶ S.artinGaloisDef_40 i := S.schemesCurvesDef_470.schemesCurvesDef_78 i

abbrev idealDef_184 (i : ℕ) : (S.artinGaloisDef_40 i).IdealSheafData := S.schemesCurvesDef_470.center i

def idealDef_222 (i : ℕ) : (S.artinGaloisDef_40 i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.artinGaloisDef_40 j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv))
    (fun j ih => idealIdealSchemeDef_4 (S.idealDef_10 j) (S.idealDef_184 j) ih) i

@[simp] theorem scheme_eq_lem_268 :
    S.idealDef_222 0 = Scheme.Hom.ker (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) := rfl

@[simp] theorem schemes_curves_eq_lem_2360 (i : ℕ) :
    S.idealDef_222 (i + 1) =
      idealIdealSchemeDef_4 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i) := rfl

abbrev schemeDef_268 (i : ℕ) : Scheme.{u} := (S.idealDef_222 i).subscheme

abbrev IsSchemesCurvesLePred14 (i : ℕ) : S.schemeDef_268 i ⟶ S.artinGaloisDef_40 i := (S.idealDef_222 i).subschemeι

theorem schemes_curves_prop_lem_114 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 i)] :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) :=
  schemes_curves_prop_of_ideal_scheme_lem_70 (S.idealDef_222 i)

theorem schemes_curves_eq_lem_532 (i : ℕ) :
    ∃ f : S.schemeDef_268 (i + 1) ⟶ S.schemeDef_268 i,
      f ≫ S.IsSchemesCurvesLePred14 i = S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i := by
  have hle : S.idealDef_222 i ≤ (S.idealDef_222 (i + 1)).map (S.idealDef_10 i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.idealDef_222 i) (S.idealDef_10 i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.idealDef_10 i)
      (schemes_curves_le_of_ideal_scheme_lem_132 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i))
  exact ⟨(S.idealDef_222 (i + 1)).subschemeMap (S.idealDef_222 i) (S.idealDef_10 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def schemesCurvesDef_570 (i : ℕ) : S.schemeDef_268 (i + 1) ⟶ S.schemeDef_268 i := (S.schemes_curves_eq_lem_532 i).choose

theorem schemes_curves_eq_lem_3074 (i : ℕ) :
    S.schemesCurvesDef_570 i ≫ S.IsSchemesCurvesLePred14 i = S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i :=
  (S.schemes_curves_eq_lem_532 i).choose_spec

def IsSuppAbsIffPred2 (i : ℕ) : Set (Set ↥(S.schemeDef_268 i)) :=
  {C | C ∈ irreducibleComponents ↥(S.schemeDef_268 i) ∧
    (S.IsSchemesCurvesLePred14 i).base '' C ⊆ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))}

theorem supp_iff_lem_74 (i : ℕ) (C : Set ↥(S.schemeDef_268 i)) :
    C ∈ S.IsSuppAbsIffPred2 i ↔
      C ∈ irreducibleComponents ↥(S.schemeDef_268 i) ∧
        (S.IsSchemesCurvesLePred14 i).base '' C ⊆ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := Iff.rfl

def schemesCurvesDef_544 (i : ℕ) : Set ↥(S.schemeDef_268 i) := ⋃₀ (S.IsSuppAbsIffPred2 i)

theorem closed_eq_lem_30 (i : ℕ) : S.schemesCurvesDef_544 i = ⋃₀ (S.IsSuppAbsIffPred2 i) := rfl

theorem closed_prop_lem_30 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i)] :
    IsClosed (S.schemesCurvesDef_544 i) := by
  have hfin : (irreducibleComponents ↥(S.schemeDef_268 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.IsSuppAbsIffPred2 i ⊆ irreducibleComponents ↥(S.schemeDef_268 i) := fun C hC =>
    ((S.supp_iff_lem_74 i C).mp hC).1
  have h_prod_hyp_16 : (S.IsSuppAbsIffPred2 i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.IsSuppAbsIffPred2 i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion h_prod_hyp_16
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def schemesCurvesDef_344 (i : ℕ) : TopologicalSpace.Closeds ↥(S.schemeDef_268 i) :=
  ⟨closure (S.schemesCurvesDef_544 i), isClosed_closure⟩

theorem schemes_curves_eq_lem_754 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i)] :
    (S.schemesCurvesDef_344 i : Set ↥(S.schemeDef_268 i)) = S.schemesCurvesDef_544 i := by
  show closure (S.schemesCurvesDef_544 i) = S.schemesCurvesDef_544 i
  exact (S.closed_prop_lem_30 i).closure_eq

def idealSchemeDef_72 (i : ℕ) : (S.schemeDef_268 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.schemesCurvesDef_344 i)

theorem ideal_scheme_eq_lem_64 (i : ℕ) :
    S.idealSchemeDef_72 i = Scheme.IdealSheafData.vanishingIdeal (S.schemesCurvesDef_344 i) := rfl

abbrev schemeDef_120 (i : ℕ) : Scheme.{u} := (S.idealSchemeDef_72 i).subscheme

abbrev schemesCurvesDef_642 (i : ℕ) : S.schemeDef_120 i ⟶ S.schemeDef_268 i := (S.idealSchemeDef_72 i).subschemeι

def schemesCurvesDef_792 (i : ℕ) : (S.schemeDef_268 i).Opens := (S.schemesCurvesDef_344 i).compl

theorem schemes_curves_eq_lem_2500 (i : ℕ) :
    ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) =
      (S.schemesCurvesDef_344 i : Set ↥(S.schemeDef_268 i))ᶜ := rfl

def idealDef_92 (i : ℕ) : (S.schemeDef_268 i).IdealSheafData :=
  (S.idealDef_184 i).comap (S.IsSchemesCurvesLePred14 i)

theorem schemes_curves_eq_lem_4096 (i : ℕ) :
    S.idealDef_92 i = (S.idealDef_184 i).comap (S.IsSchemesCurvesLePred14 i) := rfl

def idealSchemeDef_58 (i : ℕ) : (S.schemeDef_268 i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫ (S.schemesCurvesDef_792 i).ι)

theorem scheme_eq_lem_4 (i : ℕ) :
    S.idealSchemeDef_58 i =
      Scheme.Hom.ker
        (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫
          (S.schemesCurvesDef_792 i).ι) := rfl

def schemeDef_40 (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.schemeDef_120 j) i

@[simp] theorem scheme_eq_lem_336 : S.schemeDef_40 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem schemes_curves_eq_lem_3876 (i : ℕ) :
    S.schemeDef_40 (i + 1) = (S.schemeDef_40 i ⨿ S.schemeDef_120 i) := rfl

abbrev schemeDef_206 (i : ℕ) : Scheme.{u} := S.schemeDef_268 i ⨿ S.schemeDef_40 i

def schemesCurvesDef_22 (i : ℕ) : S.schemeDef_206 (i + 1) ⟶ S.schemeDef_206 i :=
  coprod.desc (S.schemesCurvesDef_570 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i)
        (S.schemesCurvesDef_642 i ≫ coprod.inl) :
      S.schemeDef_40 i ⨿ S.schemeDef_120 i ⟶ S.schemeDef_206 i)

theorem schemes_curves_eq_lem_1814 (i : ℕ) :
    (coprod.inl : S.schemeDef_268 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫ S.schemesCurvesDef_22 i =
      S.schemesCurvesDef_570 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) := by
  exact coprod.inl_desc _ _

def idealSchemeDef_50 (i : ℕ) : (S.schemeDef_206 i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.idealSchemeDef_58 i).subschemeι ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i))

theorem scheme_eq_lem_206 (i : ℕ) :
    S.idealSchemeDef_50 i =
      Scheme.Hom.ker
        ((S.idealSchemeDef_58 i).subschemeι ≫
          (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) := rfl

private theorem scheme_eq_of_ideal_lem_28 {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem scheme_eq_of_closed_lem_4 {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have h_closed_hyp_10 : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have matrix_linear_eq_zero_lem_508 : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem schemes_curves_eq_lem_2916 :
    ∃ e : S.schemeDef_206 0 ≅ Y,
      (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ e.hom ≫
          (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) = S.IsSchemesCurvesLePred14 0 := by
  have := S.closed_fld_4
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := scheme_eq_of_closed_lem_4 (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv)
  exact scheme_eq_of_ideal_lem_28 (Scheme.Hom.ker (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv))
    (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) e0 he0

def schemesCurvesDef_610 : S.schemeDef_206 0 ≅ Y := S.schemes_curves_eq_lem_2916.choose

theorem schemes_curves_eq_lem_3482 :
    (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom ≫
        (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) = S.IsSchemesCurvesLePred14 0 :=
  S.schemes_curves_eq_lem_2916.choose_spec

def schemeDef_216 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.schemesCurvesDef_22 i).op)).leftOp

theorem schemes_curves_eq_lem_3226 (i : ℕ) : S.schemeDef_216.obj (Opposite.op i) = S.schemeDef_206 i := rfl

theorem schemes_curves_eq_lem_1852 (i : ℕ) :
    S.schemeDef_216.map (homOfLE (Nat.le_succ i)).op = S.schemesCurvesDef_22 i := by
  show ((Functor.ofSequence fun j => (S.schemesCurvesDef_22 j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.schemesCurvesDef_22 i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def IsSchemesCurvesLtPred8 : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef → SchemesCurvesNs742 (S.schemeDef_216.map (homOfLE (Nat.le_succ i)).op) (S.idealSchemeDef_50 i)

def schemesCurvesDef_326 (h : S.IsSchemesCurvesLtPred8) : SchemesCurvesNs174 Y where
  length := S.mvpolyPolySuppDef
  tower := S.schemeDef_216
  isoZero := S.schemesCurvesDef_610
  center := S.idealSchemeDef_50
  prop_fld_1030 := h

@[simp] theorem schemes_curves_eq_lem_2852 (h : S.IsSchemesCurvesLtPred8) : (S.schemesCurvesDef_326 h).length = S.mvpolyPolySuppDef := rfl

@[simp] theorem schemes_curves_eq_lem_410 (h : S.IsSchemesCurvesLtPred8) : (S.schemesCurvesDef_326 h).tower = S.schemeDef_216 := rfl

theorem schemes_curves_eq_lem_1546 (h : S.IsSchemesCurvesLtPred8) : (S.schemesCurvesDef_326 h).isoZero = S.schemesCurvesDef_610 := rfl

@[simp] theorem schemes_curves_eq_lem_1286 (h : S.IsSchemesCurvesLtPred8) (i : ℕ) :
    (S.schemesCurvesDef_326 h).center i = S.idealSchemeDef_50 i := rfl

def schemesCurvesDef_126 (h : S.IsSchemesCurvesLtPred8) : SchemesCurvesNs174 Y := (S.schemesCurvesDef_326 h).schemesCurvesDef_272

end SchemesCurvesNs374

def SchemesCurvesNs374.schemeDef_180 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] :
    SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492 where
  polynomial_rings_exists_of_poly_inj_lem := A
  dim := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose
  emb := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose
  closed_fld_4 := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose_spec.1
  val_fld_4338 := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose_spec.2.1
  val_fld_658 := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose_spec.2.2
  val_fld_348 := polynomial_rings_eq_of_mvpoly_poly_lem_560 k ((h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)
  val_fld_3826 := h_step_hyp_59650 k ((h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)

def IsSchemesCurvesPropPred68 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLtPred8

def schemesCurvesDef_98 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (h : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560) : SchemesCurvesNs402.{u} := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  exact (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_126 (h k Y polynomial_rings_eq_lem_6492)

end SchemesCurvesNs936

end
