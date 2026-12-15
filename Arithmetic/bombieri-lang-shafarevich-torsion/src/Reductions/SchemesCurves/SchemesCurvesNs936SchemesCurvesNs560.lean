import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs560 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] : Type (u + 1) where
  schemeDef_56 : Scheme.{u}
  idealSchemeDef_48 : schemeDef_56 ⟶ Spec (CommRingCat.of k)
  val_fld_3576 : AlgebraicGeometry.IsAffine schemeDef_56
  val_fld_2460 : AlgebraicGeometry.Smooth idealSchemeDef_48
  val_fld_3324 : AlgebraicGeometry.LocallyOfFiniteType idealSchemeDef_48
  val_fld_5944 : AlgebraicGeometry.QuasiCompact idealSchemeDef_48
  emb : Y ⟶ schemeDef_56
  closed_fld : AlgebraicGeometry.IsClosedImmersion emb
  val_fld_658 : emb ≫ idealSchemeDef_48 = polynomial_rings_eq_lem_6492
  schemesCurvesDef_470 : SchemesCurvesNs174 schemeDef_56

namespace SchemesCurvesNs560

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

instance h_step_hyp_51368 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.IsAffine T.schemeDef_56 := T.val_fld_3576

instance h_step_hyp_20074 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.Smooth T.idealSchemeDef_48 := T.val_fld_2460

instance h_step_hyp_56962 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.LocallyOfFiniteType T.idealSchemeDef_48 :=
  T.val_fld_3324

instance h_step_hyp_40292 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.QuasiCompact T.idealSchemeDef_48 := T.val_fld_5944

instance h_step_hyp_7342 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.closed_fld

variable (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)

abbrev mvpolyPolySuppDef : ℕ := T.schemesCurvesDef_470.length

abbrev artinGaloisDef_40 (i : ℕ) : Scheme.{u} := T.schemesCurvesDef_470.IsAbsEqPred4 i

abbrev idealDef_10 (i : ℕ) : T.artinGaloisDef_40 (i + 1) ⟶ T.artinGaloisDef_40 i := T.schemesCurvesDef_470.schemesCurvesDef_78 i

abbrev idealDef_184 (i : ℕ) : (T.artinGaloisDef_40 i).IdealSheafData := T.schemesCurvesDef_470.center i

def idealDef_222 (i : ℕ) : (T.artinGaloisDef_40 i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.artinGaloisDef_40 j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv))
    (fun j ih => idealIdealSchemeDef_4 (T.idealDef_10 j) (T.idealDef_184 j) ih) i

@[simp] theorem scheme_eq_lem_268 :
    T.idealDef_222 0 = Scheme.Hom.ker (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv) := rfl

@[simp] theorem schemes_curves_eq_lem_2360 (i : ℕ) :
    T.idealDef_222 (i + 1) =
      idealIdealSchemeDef_4 (T.idealDef_10 i) (T.idealDef_184 i) (T.idealDef_222 i) := rfl

abbrev schemeDef_268 (i : ℕ) : Scheme.{u} := (T.idealDef_222 i).subscheme

abbrev IsSchemesCurvesLePred14 (i : ℕ) : T.schemeDef_268 i ⟶ T.artinGaloisDef_40 i := (T.idealDef_222 i).subschemeι

theorem schemes_curves_le_lem_140 (i : ℕ) :
    (T.idealDef_222 i).comap (T.idealDef_10 i) ≤ T.idealDef_222 (i + 1) :=
  schemes_curves_le_of_ideal_scheme_lem_132 _ _ _

theorem schemes_curves_eq_lem_532 (i : ℕ) :
    ∃ f : T.schemeDef_268 (i + 1) ⟶ T.schemeDef_268 i,
      f ≫ T.IsSchemesCurvesLePred14 i = T.IsSchemesCurvesLePred14 (i + 1) ≫ T.idealDef_10 i := by
  have hle : T.idealDef_222 i ≤ (T.idealDef_222 (i + 1)).map (T.idealDef_10 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.schemes_curves_le_lem_140 i)
  exact ⟨(T.idealDef_222 (i + 1)).subschemeMap (T.idealDef_222 i) (T.idealDef_10 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.idealDef_222 (i + 1)) (T.idealDef_222 i)
      (T.idealDef_10 i) hle⟩

def schemesCurvesDef_570 (i : ℕ) : T.schemeDef_268 (i + 1) ⟶ T.schemeDef_268 i := (T.schemes_curves_eq_lem_532 i).choose

theorem schemes_curves_eq_lem_3074 (i : ℕ) :
    T.schemesCurvesDef_570 i ≫ T.IsSchemesCurvesLePred14 i = T.IsSchemesCurvesLePred14 (i + 1) ≫ T.idealDef_10 i :=
  (T.schemes_curves_eq_lem_532 i).choose_spec

def IsSuppAbsIffPred2 (i : ℕ) : Set (Set ↥(T.schemeDef_268 i)) :=
  {C | C ∈ irreducibleComponents ↥(T.schemeDef_268 i) ∧
    (T.IsSchemesCurvesLePred14 i).base '' C ⊆ ((T.idealDef_184 i).support : Set ↥(T.artinGaloisDef_40 i))}

theorem supp_iff_lem_74 (i : ℕ) (C : Set ↥(T.schemeDef_268 i)) :
    C ∈ T.IsSuppAbsIffPred2 i ↔
      C ∈ irreducibleComponents ↥(T.schemeDef_268 i) ∧
        (T.IsSchemesCurvesLePred14 i).base '' C ⊆ ((T.idealDef_184 i).support : Set ↥(T.artinGaloisDef_40 i)) := Iff.rfl

def schemesCurvesDef_544 (i : ℕ) : Set ↥(T.schemeDef_268 i) := ⋃₀ (T.IsSuppAbsIffPred2 i)

theorem closed_eq_lem_30 (i : ℕ) : T.schemesCurvesDef_544 i = ⋃₀ (T.IsSuppAbsIffPred2 i) := rfl

theorem closed_prop_lem_30 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.schemeDef_268 i)] :
    IsClosed (T.schemesCurvesDef_544 i) := by
  have h_le_hyp_2146 : (irreducibleComponents ↥(T.schemeDef_268 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.IsSuppAbsIffPred2 i ⊆ irreducibleComponents ↥(T.schemeDef_268 i) :=
    fun C hC => ((T.supp_iff_lem_74 i C).mp hC).1
  have hfin : (T.IsSuppAbsIffPred2 i).Finite := h_le_hyp_2146.subset hsub
  rw [T.closed_eq_lem_30 i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def schemesCurvesDef_344 (i : ℕ) : TopologicalSpace.Closeds ↥(T.schemeDef_268 i) :=
  ⟨closure (T.schemesCurvesDef_544 i), isClosed_closure⟩

theorem schemes_curves_eq_lem_754 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.schemeDef_268 i)] :
    (T.schemesCurvesDef_344 i : Set ↥(T.schemeDef_268 i)) = T.schemesCurvesDef_544 i := by
  show closure (T.schemesCurvesDef_544 i) = T.schemesCurvesDef_544 i
  exact (T.closed_prop_lem_30 i).closure_eq

def idealSchemeDef_72 (i : ℕ) : (T.schemeDef_268 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.schemesCurvesDef_344 i)

theorem ideal_scheme_eq_lem_64 (i : ℕ) :
    T.idealSchemeDef_72 i = Scheme.IdealSheafData.vanishingIdeal (T.schemesCurvesDef_344 i) := rfl

abbrev schemeDef_120 (i : ℕ) : Scheme.{u} := (T.idealSchemeDef_72 i).subscheme

abbrev schemesCurvesDef_642 (i : ℕ) : T.schemeDef_120 i ⟶ T.schemeDef_268 i := (T.idealSchemeDef_72 i).subschemeι

def schemesCurvesDef_792 (i : ℕ) : (T.schemeDef_268 i).Opens := (T.schemesCurvesDef_344 i).compl

theorem schemes_curves_eq_lem_2500 (i : ℕ) :
    ((T.schemesCurvesDef_792 i : (T.schemeDef_268 i).Opens) : Set ↥(T.schemeDef_268 i)) =
      (T.schemesCurvesDef_344 i : Set ↥(T.schemeDef_268 i))ᶜ := rfl

def idealDef_92 (i : ℕ) : (T.schemeDef_268 i).IdealSheafData :=
  (T.idealDef_184 i).comap (T.IsSchemesCurvesLePred14 i)

theorem schemes_curves_eq_lem_4096 (i : ℕ) :
    T.idealDef_92 i = (T.idealDef_184 i).comap (T.IsSchemesCurvesLePred14 i) := rfl

def idealSchemeDef_58 (i : ℕ) : (T.schemeDef_268 i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.idealDef_92 i).comap (T.schemesCurvesDef_792 i).ι).subschemeι ≫ (T.schemesCurvesDef_792 i).ι)

theorem scheme_eq_lem_4 (i : ℕ) :
    T.idealSchemeDef_58 i =
      Scheme.Hom.ker
        (((T.idealDef_92 i).comap (T.schemesCurvesDef_792 i).ι).subschemeι ≫
          (T.schemesCurvesDef_792 i).ι) := rfl

def schemeDef_40 (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.schemeDef_120 j) i

@[simp] theorem scheme_eq_lem_336 : T.schemeDef_40 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem schemes_curves_eq_lem_3876 (i : ℕ) :
    T.schemeDef_40 (i + 1) = (T.schemeDef_40 i ⨿ T.schemeDef_120 i) := rfl

abbrev schemeDef_206 (i : ℕ) : Scheme.{u} := T.schemeDef_268 i ⨿ T.schemeDef_40 i

def schemesCurvesDef_22 (i : ℕ) : T.schemeDef_206 (i + 1) ⟶ T.schemeDef_206 i :=
  coprod.desc (T.schemesCurvesDef_570 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.schemeDef_40 i ⟶ T.schemeDef_206 i)
        (T.schemesCurvesDef_642 i ≫ coprod.inl) :
      T.schemeDef_40 i ⨿ T.schemeDef_120 i ⟶ T.schemeDef_206 i)

theorem schemes_curves_eq_lem_1814 (i : ℕ) :
    (coprod.inl : T.schemeDef_268 (i + 1) ⟶ T.schemeDef_206 (i + 1)) ≫ T.schemesCurvesDef_22 i =
      T.schemesCurvesDef_570 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i) := by
  exact coprod.inl_desc (T.schemesCurvesDef_570 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i))
    (coprod.desc (coprod.inr : T.schemeDef_40 i ⟶ T.schemeDef_206 i)
      (T.schemesCurvesDef_642 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i)) :
      T.schemeDef_40 i ⨿ T.schemeDef_120 i ⟶ T.schemeDef_206 i)

theorem schemes_curves_eq_lem_1202 (i : ℕ) :
    (coprod.inl : T.schemeDef_40 i ⟶ T.schemeDef_40 (i + 1)) ≫
        (coprod.inr : T.schemeDef_40 (i + 1) ⟶ T.schemeDef_206 (i + 1)) ≫ T.schemesCurvesDef_22 i =
      (coprod.inr : T.schemeDef_40 i ⟶ T.schemeDef_206 i) := by
  have h : (coprod.inr : T.schemeDef_40 (i + 1) ⟶ T.schemeDef_206 (i + 1)) ≫ T.schemesCurvesDef_22 i =
      (coprod.desc (coprod.inr : T.schemeDef_40 i ⟶ T.schemeDef_206 i)
          (T.schemesCurvesDef_642 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i)) :
        T.schemeDef_40 i ⨿ T.schemeDef_120 i ⟶ T.schemeDef_206 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.schemeDef_40 (i + 1) ⟶ T.schemeDef_206 i =>
        (coprod.inl : T.schemeDef_40 i ⟶ T.schemeDef_40 (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.schemeDef_40 i ⟶ T.schemeDef_206 i)
      (T.schemesCurvesDef_642 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i)))

theorem schemes_curves_eq_lem_1462 (i : ℕ) :
    (coprod.inr : T.schemeDef_120 i ⟶ T.schemeDef_40 (i + 1)) ≫
        (coprod.inr : T.schemeDef_40 (i + 1) ⟶ T.schemeDef_206 (i + 1)) ≫ T.schemesCurvesDef_22 i =
      T.schemesCurvesDef_642 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i) := by
  have h1 : (coprod.inr : T.schemeDef_40 (i + 1) ⟶ T.schemeDef_206 (i + 1)) ≫ T.schemesCurvesDef_22 i =
      (coprod.desc (coprod.inr : T.schemeDef_40 i ⟶ T.schemeDef_206 i)
          (T.schemesCurvesDef_642 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i)) :
        T.schemeDef_40 i ⨿ T.schemeDef_120 i ⟶ T.schemeDef_206 i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.schemeDef_120 i ⟶ T.schemeDef_40 i ⨿ T.schemeDef_120 i) ≫
      (coprod.desc (coprod.inr : T.schemeDef_40 i ⟶ T.schemeDef_206 i)
          (T.schemesCurvesDef_642 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i)) :
        T.schemeDef_40 i ⨿ T.schemeDef_120 i ⟶ T.schemeDef_206 i) =
      T.schemesCurvesDef_642 i ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.schemeDef_40 (i + 1) ⟶ T.schemeDef_206 i =>
        (coprod.inr : T.schemeDef_120 i ⟶ T.schemeDef_40 (i + 1)) ≫ f) h1)
    h2

def idealSchemeDef_50 (i : ℕ) : (T.schemeDef_206 i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.idealSchemeDef_58 i).subschemeι ≫ (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i))

theorem scheme_eq_lem_206 (i : ℕ) :
    T.idealSchemeDef_50 i =
      Scheme.Hom.ker
        ((T.idealSchemeDef_58 i).subschemeι ≫
          (coprod.inl : T.schemeDef_268 i ⟶ T.schemeDef_206 i)) := rfl

private theorem scheme_eq_of_closed_lem_34 {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem schemes_curves_eq_of_scheme_lem_804 {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem schemes_curves_eq_lem_2916 :
    ∃ e : T.schemeDef_206 0 ≅ Y,
      (coprod.inl : T.schemeDef_268 0 ⟶ T.schemeDef_206 0) ≫ e.hom ≫
          (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv) = T.IsSchemesCurvesLePred14 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := scheme_eq_of_closed_lem_34
    (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv)
  have hB : IsInitial (T.schemeDef_40 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    schemes_curves_eq_of_scheme_lem_804 (A := T.schemeDef_268 0) (B := T.schemeDef_40 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv)) he

def schemesCurvesDef_610 : T.schemeDef_206 0 ≅ Y := T.schemes_curves_eq_lem_2916.choose

theorem schemes_curves_eq_lem_3482 :
    (coprod.inl : T.schemeDef_268 0 ⟶ T.schemeDef_206 0) ≫ T.schemesCurvesDef_610.hom ≫
        (T.emb ≫ T.schemesCurvesDef_470.isoZero.inv) = T.IsSchemesCurvesLePred14 0 :=
  T.schemes_curves_eq_lem_2916.choose_spec

def schemeDef_216 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.schemesCurvesDef_22 i).op)).leftOp

theorem schemes_curves_eq_lem_3226 (i : ℕ) : T.schemeDef_216.obj (Opposite.op i) = T.schemeDef_206 i := rfl

theorem schemes_curves_eq_lem_1852 (i : ℕ) :
    T.schemeDef_216.map (homOfLE (Nat.le_succ i)).op = T.schemesCurvesDef_22 i := by
  show ((Functor.ofSequence (fun j => (T.schemesCurvesDef_22 j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.schemesCurvesDef_22 i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def IsSchemesCurvesLtPred8 : Prop :=
  ∀ i, i < T.mvpolyPolySuppDef → SchemesCurvesNs742 (T.schemeDef_216.map (homOfLE (Nat.le_succ i)).op) (T.idealSchemeDef_50 i)

def schemesCurvesDef_326 (h : T.IsSchemesCurvesLtPred8) : SchemesCurvesNs174 Y where
  length := T.mvpolyPolySuppDef
  tower := T.schemeDef_216
  isoZero := T.schemesCurvesDef_610
  center := T.idealSchemeDef_50
  prop_fld_1030 := h

@[simp] theorem schemes_curves_eq_lem_2852 (h : T.IsSchemesCurvesLtPred8) : (T.schemesCurvesDef_326 h).length = T.mvpolyPolySuppDef := rfl

@[simp] theorem schemes_curves_eq_lem_410 (h : T.IsSchemesCurvesLtPred8) : (T.schemesCurvesDef_326 h).tower = T.schemeDef_216 := rfl

theorem schemes_curves_eq_lem_1546 (h : T.IsSchemesCurvesLtPred8) : (T.schemesCurvesDef_326 h).isoZero = T.schemesCurvesDef_610 := rfl

@[simp] theorem schemes_curves_eq_lem_1286 (h : T.IsSchemesCurvesLtPred8) (i : ℕ) :
    (T.schemesCurvesDef_326 h).center i = T.idealSchemeDef_50 i := rfl

def schemesCurvesDef_126 (h : T.IsSchemesCurvesLtPred8) : SchemesCurvesNs174 Y := (T.schemesCurvesDef_326 h).schemesCurvesDef_272

end SchemesCurvesNs560

private theorem schemes_curves_finite_lem_16 (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (schemesCurvesDef_584 k (ULift.{u} (Fin n))) := by
  unfold schemesCurvesDef_584
  infer_instance

private theorem schemes_curves_prop_lem_498 (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (schemesCurvesDef_584 k (ULift.{u} (Fin n))) := by
  unfold schemesCurvesDef_584
  infer_instance

namespace SchemesCurvesNs374

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

def schemesCurvesDef_384 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492 where
  schemeDef_56 := S.schemeDef_56
  idealSchemeDef_48 := S.idealSchemeDef_48
  val_fld_3576 := inferInstance
  val_fld_2460 := S.val_fld_348
  val_fld_3324 := schemes_curves_finite_lem_16 k S.dim
  val_fld_5944 := schemes_curves_prop_lem_498 k S.dim
  emb := S.emb
  closed_fld := S.closed_fld_4
  val_fld_658 := S.val_fld_658
  schemesCurvesDef_470 := S.schemesCurvesDef_470

theorem schemes_curves_eq_lem_480 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    S.schemesCurvesDef_384.schemeDef_56 = S.schemeDef_56 := rfl

theorem schemes_curves_eq_lem_3458 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    S.schemesCurvesDef_384.emb = S.emb := rfl

theorem schemes_curves_eq_lem_4060 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    S.schemesCurvesDef_384.schemesCurvesDef_470 = S.schemesCurvesDef_470 := rfl

theorem schemes_curves_eq_lem_1948 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (i : ℕ) :
    S.schemesCurvesDef_384.artinGaloisDef_40 i = S.artinGaloisDef_40 i := rfl

theorem schemes_curves_eq_lem_3250 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (i : ℕ) :
    S.schemesCurvesDef_384.idealDef_222 i = S.idealDef_222 i := rfl

theorem schemes_curves_iff_lem_114 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    S.schemesCurvesDef_384.IsSchemesCurvesLtPred8 ↔ S.IsSchemesCurvesLtPred8 := Iff.rfl

theorem schemes_curves_eq_lem_4092 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) :
    S.schemesCurvesDef_384.schemesCurvesDef_326 ((schemes_curves_iff_lem_114 S).mpr h) = S.schemesCurvesDef_326 h := rfl

theorem schemes_curves_eq_lem_3378 (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) :
    S.schemesCurvesDef_384.schemesCurvesDef_126 ((schemes_curves_iff_lem_114 S).mpr h) = S.schemesCurvesDef_126 h := by
  show (S.schemesCurvesDef_384.schemesCurvesDef_326 ((schemes_curves_iff_lem_114 S).mpr h)).schemesCurvesDef_272
      = (S.schemesCurvesDef_326 h).schemesCurvesDef_272
  exact congrArg SchemesCurvesNs174.schemesCurvesDef_272 (schemes_curves_eq_lem_4092 S h)

end SchemesCurvesNs374

namespace SchemesCurvesNs736

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

def schemesCurvesDef_384 (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492 where
  schemeDef_56 := D.schemeDef_56
  idealSchemeDef_48 := D.idealSchemeDef_48
  val_fld_3576 := D.val_fld_3576
  val_fld_2460 := D.val_fld_2460
  val_fld_3324 := D.val_fld_3324
  val_fld_5944 := D.val_fld_5944
  emb := D.emb
  closed_fld := D.closed_fld
  val_fld_658 := D.comp_eq
  schemesCurvesDef_470 :=
    (A k D.schemeDef_56 D.idealSchemeDef_48 (Scheme.Hom.ker D.emb) D.val_fld_4150
      ([] : List D.schemeDef_56.IdealSheafData) D.val_fld_760).toSchemesCurvesNs174

theorem schemes_curves_eq_lem_480 (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    (D.schemesCurvesDef_384 A).schemeDef_56 = D.schemeDef_56 := rfl

theorem schemes_curves_eq_lem_3458 (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    (D.schemesCurvesDef_384 A).emb = D.emb := rfl

theorem schemes_curves_eq_lem_4060 (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    (D.schemesCurvesDef_384 A).schemesCurvesDef_470 =
      (A k D.schemeDef_56 D.idealSchemeDef_48 (Scheme.Hom.ker D.emb) D.val_fld_4150
        ([] : List D.schemeDef_56.IdealSheafData) D.val_fld_760).toSchemesCurvesNs174 := rfl

end SchemesCurvesNs736

def SchemeStruct58 (A : IdealSchemeStruct58.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492),
    (D.schemesCurvesDef_384 A).IsSchemesCurvesLtPred8

def schemeDef_78 (A : IdealSchemeStruct58.{u}) (h : SchemeStruct58 A) : SchemesCurvesNs868.{u} := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ D
  exact (D.schemesCurvesDef_384 A).schemesCurvesDef_126 (h k Y polynomial_rings_eq_lem_6492 D)

theorem schemes_curves_eq_of_scheme_lem_934 (A : IdealSchemeStruct58.{u}) (h : SchemeStruct58 A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) :
    schemeDef_78 A h k Y polynomial_rings_eq_lem_6492 D = (D.schemesCurvesDef_384 A).schemesCurvesDef_126 (h k Y polynomial_rings_eq_lem_6492 D) := rfl

def schemeDef_188 (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] :
    SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492 where
  schemeDef_56 := schemeDef_222 k (ULift.{u} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose))
  idealSchemeDef_48 := schemesCurvesDef_584 k (ULift.{u} (Fin (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose))
  emb := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose
  val_fld_3576 := inferInstance
  val_fld_2460 := polynomial_rings_eq_of_mvpoly_poly_lem_560 k ((h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)
  val_fld_3324 :=
    schemes_curves_finite_lem_16 k ((h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)
  val_fld_5944 :=
    schemes_curves_prop_lem_498 k ((h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)
  closed_fld := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose_spec.1
  val_fld_4150 := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose_spec.2.1
  comp_eq := (h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose_spec.choose_spec.2.2
  val_fld_760 := h_step_hyp_59650 k ((h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)

theorem schemes_curves_eq_of_scheme_lem_920 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] :
    (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A =
      (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 := rfl

def schemesCurvesDef_234 (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    SchemeStruct86.{u} := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  exact schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492

theorem schemes_curves_eq_of_scheme_lem_546 (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    schemesCurvesDef_234 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 = schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 := rfl

theorem schemes_curves_prop_of_scheme_lem_702 (A : IdealSchemeStruct58.{u}) (h : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hw : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    schemeDef_78 A h k Y polynomial_rings_eq_lem_6492 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) =
      schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 hw k Y polynomial_rings_eq_lem_6492 := by
  have hT := schemes_curves_eq_of_scheme_lem_920 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492
  have key : ∀ (T₁ T₂ : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492), T₁ = T₂ →
      ∀ (h₁ : T₁.IsSchemesCurvesLtPred8) (h₂ : T₂.IsSchemesCurvesLtPred8),
        T₁.schemesCurvesDef_126 h₁ = T₂.schemesCurvesDef_126 h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc schemeDef_78 A h k Y polynomial_rings_eq_lem_6492 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)
      = ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A).schemesCurvesDef_126
          (h k Y polynomial_rings_eq_lem_6492 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)) :=
        schemes_curves_eq_of_scheme_lem_934 A h k Y polynomial_rings_eq_lem_6492 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)
    _ = ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384).schemesCurvesDef_126
          ((SchemesCurvesNs374.schemes_curves_iff_lem_114
            (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)).mpr (hw k Y polynomial_rings_eq_lem_6492)) :=
        key _ _ hT _ _
    _ = (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_126 (hw k Y polynomial_rings_eq_lem_6492) :=
        SchemesCurvesNs374.schemes_curves_eq_lem_3378 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)
          (hw k Y polynomial_rings_eq_lem_6492)
    _ = schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 hw k Y polynomial_rings_eq_lem_6492 := rfl

end SchemesCurvesNs936

end
