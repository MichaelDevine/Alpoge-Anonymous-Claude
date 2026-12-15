import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SumExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

universe u

def IsSchemesCurvesIffPred4 (m : ℕ) (S : Finset (Fin m)) : Finset (ULift.{u} (Fin m)) :=
  S.map ⟨fun j => (ULift.up j : ULift.{u} (Fin m)), fun _ _ h => congrArg ULift.down h⟩

@[simp] theorem schemes_curves_iff_lem_28 {m : ℕ} (S : Finset (Fin m)) (x : ULift.{u} (Fin m)) :
    x ∈ IsSchemesCurvesIffPred4.{u} m S ↔ x.down ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.down, h, rfl⟩

theorem schemes_curves_iff_lem_60 {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ IsSchemesCurvesIffPred4.{u} m S ↔ j ∈ S :=
  schemes_curves_iff_lem_28 S _

theorem schemes_curves_mem_lem_342 {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ IsSchemesCurvesIffPred4.{u} m S :=
  (schemes_curves_iff_lem_28 S _).mpr hj

theorem schemes_curves_mem_lem_158 {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ IsSchemesCurvesIffPred4.{u} m S) : x.down ∈ S :=
  (schemes_curves_iff_lem_28 S x).mp hx

abbrev mvpolyPolyIdealDef_36 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  mvpolyPolyIdealDef_54 k (IsSchemesCurvesIffPred4.{u} m S)

def mvpolyPolyDef_316 (k : Type u) [Field k] (m : ℕ) :
    schemeDef_144 k m ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)

private theorem schemes_curves_eq_of_scheme_lem_858 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) : (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

private theorem scheme_eq_lem_132 {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x)
      = (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso S).hom]
    simp [Scheme.ΓSpecIso_naturality]
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom x
      = (f ≫ (Scheme.ΓSpecIso S).inv).hom x := by rw [h]
  exact h2

private theorem mvpoly_poly_scheme_eq_lem_28 (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (mvpolyPolyDef_316 k m).inv.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) j)
      = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j) := by
  apply AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord

private theorem mvpoly_poly_scheme_eq_lem_2 (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (mvpolyPolyDef_316 k m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j))
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  rw [← mvpoly_poly_scheme_eq_lem_28 k m j, ← schemes_curves_eq_of_scheme_lem_858, Iso.hom_inv_id]
  simp

private theorem mvpoly_poly_eq_lem_2274 (k : Type u) [Field k] (m : ℕ) :
    (mvpolyPolyDef_316 k m).inv ≫ schemesCurvesDef_378 k m
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
  simp [mvpolyPolyDef_316, schemesCurvesDef_378]

abbrev schemeDef_84 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) : Scheme.{u} :=
  idealSchemeIdealDef_6 (mvpolyPolyIdealDef_36 k m S)

def schemesCurvesDef_842 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    schemeDef_84 k m S ⟶ schemeDef_144 k m :=
  SchemesCurvesNs310.idealDef_60 (mvpolyPolyIdealDef_36 k m S) ≫ (mvpolyPolyDef_316 k m).inv

private theorem schemes_curves_eq_lem_648 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (idealSchemeIdealDef_16 (mvpolyPolyIdealDef_36 k m S)).comap (mvpolyPolyDef_316 k m).hom
      = idealDef_246 k m S := by
  have : IsAffine (schemeDef_144 k m) := inferInstance
  have h_closed_hyp_32 : ((mvpolyPolyDef_316 k m).hom.appTop.hom) ''
      (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom) ''
        ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(IsSchemesCurvesIffPred4.{u} m S) : Set (ULift.{u} (Fin m)))))
      = (fun i => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (↑S : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j.down, Finset.mem_coe.mpr (schemes_curves_mem_lem_158 (Finset.mem_coe.mp hj)),
        (mvpoly_poly_scheme_eq_lem_2 k m j).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X (ULift.up i)),
        ⟨MvPolynomial.X (ULift.up i),
          ⟨ULift.up i, Finset.mem_coe.mpr (schemes_curves_mem_lem_342 (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩,
        ?_⟩
      exact mvpoly_poly_scheme_eq_lem_2 k m (ULift.up i)
  have hI : (mvpolyPolyIdealDef_36 k m S : Ideal (MvPolynomial (ULift.{u} (Fin m)) k))
      = Ideal.span ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(IsSchemesCurvesIffPred4.{u} m S) : Set (ULift.{u} (Fin m)))) :=
    mvpoly_poly_ideal_eq_lem_64 k (IsSchemesCurvesIffPred4.{u} m S)
  rw [ideal_scheme_eq_lem_60, Scheme.IdealSheafData.ideal_eq_lem_30, ideal_scheme_eq_lem_48, hI,
    Ideal.map_span, Ideal.map_span, h_closed_hyp_32]

theorem schemes_curves_prop_lem_572 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    SchemesCurvesNs742 (schemesCurvesDef_842 k m S) (idealDef_246 k m S) := by
  rw [← schemes_curves_eq_lem_648 k m S]
  exact (schemes_curves_prop_of_ideal_lem_200 (mvpolyPolyIdealDef_36 k m S)).schemes_curves_prop_of_ideal_scheme_lem_250
    (mvpolyPolyDef_316 k m).symm

abbrev schemesCurvesDef_160 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    ↥(mvpolyPolyIdealDef_36 k m S) :=
  schemesCurvesDef_110 k (IsSchemesCurvesIffPred4.{u} m S) (ULift.up s) (schemes_curves_mem_lem_342 hs)

abbrev mvpolyPolyDef_1234 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :=
  HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_36 k m S))
    (polyIdealIdealDef (mvpolyPolyIdealDef_36 k m S) (schemesCurvesDef_160 k m S s hs))

def mvpolyPolyDef_966 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    mvpolyPolyDef_1234 k m S s hs ≃+* MvPolynomial (ULift.{u} (Fin m)) k :=
  @bijDef_20 k _ (ULift.{u} (Fin m)) (Classical.decEq _) (IsSchemesCurvesIffPred4.{u} m S) (ULift.up s)
    (schemes_curves_mem_lem_342 hs)

def mvpolyPolyDef_994 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CommRingCat.of (mvpolyPolyDef_1234 k m S s hs) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) :=
  (mvpolyPolyDef_966 k m S s hs).toCommRingCatIso

def mvpolyPolyDef_140 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (mvpolyPolyDef_1234 k m S s hs)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) where
  hom := Spec.map (mvpolyPolyDef_994 k m S s hs).inv
  inv := Spec.map (mvpolyPolyDef_994 k m S s hs).hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def schemeDef_134 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (mvpolyPolyDef_1234 k m S s hs)) ≅ schemeDef_144 k m :=
  mvpolyPolyDef_140 k m S s hs ≪≫ (mvpolyPolyDef_316 k m).symm

def schemesCurvesDef_614 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ S) :
    Spec (CommRingCat.of (mvpolyPolyDef_1234 k m S s hs)) ⟶ schemeDef_84 k m S :=
  idealDef_34 (mvpolyPolyIdealDef_36 k m S) (schemesCurvesDef_160 k m S s hs)

instance h_step_hyp_35360 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (hs : s ∈ S) : IsOpenImmersion (schemesCurvesDef_614 k m S s hs) :=
  h_step_hyp_12306 (mvpolyPolyIdealDef_36 k m S) (schemesCurvesDef_160 k m S s hs)

private def mvpolyPolyDef_24 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  @prime_prop_lem_6 k _ (ULift.{u} (Fin m)) (Classical.decEq _) (IsSchemesCurvesIffPred4.{u} m S) (ULift.up s)

private theorem schemes_curves_eq_lem_1446 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    Spec.map (CommRingCat.ofHom (mvpolyPolyDef_24 k m S s).toRingHom)
        ≫ (mvpolyPolyDef_316 k m).inv
      = (mvpolyPolyDef_316 k m).inv ≫ schemesCurvesDef_616 k m S s := by
  refine AffineSpace.hom_ext ?_ ?_
  · show (Spec.map (CommRingCat.ofHom (mvpolyPolyDef_24 k m S s).toRingHom)
          ≫ (mvpolyPolyDef_316 k m).inv) ≫ schemesCurvesDef_378 k m
      = ((mvpolyPolyDef_316 k m).inv ≫ schemesCurvesDef_616 k m S s) ≫ schemesCurvesDef_378 k m
    rw [Category.assoc, Category.assoc, schemes_curves_eq_lem_2800, mvpoly_poly_eq_lem_2274,
      ← Spec.map_comp]
    congr 1
    ext r
    simp [mvpolyPolyDef_24]
  · intro i
    show (Spec.map (CommRingCat.ofHom (mvpolyPolyDef_24 k m S s).toRingHom)
          ≫ (mvpolyPolyDef_316 k m).inv).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = ((mvpolyPolyDef_316 k m).inv ≫ schemesCurvesDef_616 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
    rw [schemes_curves_eq_of_scheme_lem_858, schemes_curves_eq_of_scheme_lem_858, mvpoly_poly_scheme_eq_lem_28,
      scheme_eq_lem_132, schemes_curves_ne_lem_12]
    by_cases hc : i.down ∈ S ∧ i.down ≠ s
    · rw [if_pos hc, map_mul, mvpoly_poly_scheme_eq_lem_28, mvpoly_poly_scheme_eq_lem_28]
      simp [mvpolyPolyDef_24, ULift.ext_iff, hc.1, hc.2]
    · rw [if_neg hc, mvpoly_poly_scheme_eq_lem_28]
      simp [mvpolyPolyDef_24, ULift.ext_iff, hc]

theorem schemes_curves_eq_lem_2480 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    schemesCurvesDef_614 k m S s hs ≫ schemesCurvesDef_842 k m S =
      (schemeDef_134 k m S s hs).hom ≫ schemesCurvesDef_616 k m S s := by
  have hcomp : (mvpolyPolyDef_966 k m S s hs).symm.toRingHom.comp
      (mvpolyPolyDef_24 k m S s).toRingHom
      = idealDef_158 (mvpolyPolyIdealDef_36 k m S) (schemesCurvesDef_160 k m S s hs) :=
    @schemes_curves_eq_lem_2020 k _ (ULift.{u} (Fin m)) (Classical.decEq _)
      (IsSchemesCurvesIffPred4.{u} m S) (ULift.up s) (schemes_curves_mem_lem_342 hs)
  have h_eq_hyp_6194 : CommRingCat.ofHom (idealDef_158 (mvpolyPolyIdealDef_36 k m S) (schemesCurvesDef_160 k m S s hs))
      = CommRingCat.ofHom (mvpolyPolyDef_24 k m S s).toRingHom ≫
        CommRingCat.ofHom (mvpolyPolyDef_966 k m S s hs).symm.toRingHom := by
    rw [← hcomp]
    rfl
  show idealDef_34 (mvpolyPolyIdealDef_36 k m S) (schemesCurvesDef_160 k m S s hs) ≫
      (SchemesCurvesNs310.idealDef_60 (mvpolyPolyIdealDef_36 k m S) ≫ (mvpolyPolyDef_316 k m).inv)
    = (schemeDef_134 k m S s hs).hom ≫ schemesCurvesDef_616 k m S s
  rw [← Category.assoc, schemes_curves_eq_of_ideal_lem_82, schemes_curves_eq_of_ideal_lem_300, h_eq_hyp_6194,
    Spec.map_comp, Category.assoc, schemes_curves_eq_lem_1446 k m S s, ← Category.assoc]
  rfl

theorem scheme_eq_lem_274 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (⨆ i : ↥S, Scheme.Hom.opensRange (schemesCurvesDef_614 k m S i.1 i.2))
      = (⊤ : (schemeDef_84 k m S).Opens) := by
  refine le_antisymm le_top ?_
  rw [← scheme_eq_lem_308 k (IsSchemesCurvesIffPred4.{u} m S)]
  refine iSup_le fun j => ?_
  refine le_iSup_of_le ⟨j.1.down, schemes_curves_mem_lem_158 j.2⟩ ?_
  exact le_rfl

end SchemesCurvesNs936

end
