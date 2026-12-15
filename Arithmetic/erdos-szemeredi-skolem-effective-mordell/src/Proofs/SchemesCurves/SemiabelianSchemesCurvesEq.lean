import Proofs.SchemesCurves.SemiabelianMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace SchemesCurvesNs86

open Limits

variable {K : Type} [Field K]

theorem schemes_curves_eq_lem_2992 (A : AbelianVariety K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.SchemesCurvesStruct8)) := by
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  rw [show CommRingCat.ofHom (algebraMap K A.SchemesCurvesStruct8) = (Scheme.ΓSpecIso (.of K)).inv ≫
    A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ from rfl, Iso.hom_inv_id_assoc]

theorem schemes_curves_eq_of_irred_surj_lem {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)


theorem schemes_curves_eq_lem_1260 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (s : A.toOver ⟶ C.toOver) (hs : s ≫ p = 𝟙 _) :
    p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left := by
  apply schemes_curves_eq_of_irred_surj_lem
  intro y
  refine ⟨s.left y, ?_⟩
  change (s.left ≫ p.left) y = y
  rw [← Over.comp_left, hs]
  rfl

def schemesCurvesDef_62 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.toOver.left.functionField ⟶ C.toOver.left.functionField :=
  A.toOver.left.presheaf.stalkSpecializes (specializes_of_eq h) ≫ p.left.stalkMap _

theorem schemes_curves_eq_lem_430 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    Spec.map (schemesCurvesDef_62 p h) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [schemesCurvesDef_62, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem polynomial_rings_eq_of_inj_lem_36 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    CommRingCat.ofHom (algebraMap K A.SchemesCurvesStruct8) ≫ schemesCurvesDef_62 p h =
      CommRingCat.ofHom (algebraMap K C.SchemesCurvesStruct8) := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← schemes_curves_eq_lem_2992, ← schemes_curves_eq_lem_2992, ← Category.assoc,
    schemes_curves_eq_lem_430, Category.assoc, Over.w p]

def schemesCurvesDef_492 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.SchemesCurvesStruct8 →ₐ[K] C.SchemesCurvesStruct8 where
  toRingHom := (schemesCurvesDef_62 p h).hom
  commutes' r := congrArg (fun f => f.hom r) (polynomial_rings_eq_of_inj_lem_36 p h)

theorem schemes_curves_eq_lem_224 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.SchemesCurvesStruct8) (hS : ∀ x, (schemesCurvesDef_62 p h).hom x ∈ S) :
    Spec.map (CommRingCat.ofHom (algebraMap S C.SchemesCurvesStruct8)) ≫
      Spec.map (CommRingCat.ofHom ((schemesCurvesDef_62 p h).hom.codRestrict S hS)) ≫
        A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [← Spec.map_comp_assoc, ← schemes_curves_eq_lem_430 p h]
  rfl

def schemesCurvesDef_542 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.SchemesCurvesStruct8) (hS : ∀ x, (schemesCurvesDef_62 p h).hom x ∈ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) ⟶ A.toOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      ((schemesCurvesDef_62 p h).hom.codRestrict S hS)) ≫
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) (by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap K S))
      rw [Category.assoc, schemes_curves_eq_lem_2992, ← Spec.map_comp]
      congr 1
      ext r
      exact (schemesCurvesDef_492 p h).commutes r)

end SchemesCurvesNs86

theorem SchemesCurvesNs86 : IsCoreArithmeticEqPred1430 := by
  intro hG K _ A B C p q hpq
  have hfst : inv (lift p q) ≫ p = fst A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_fst]
  have hsnd : inv (lift p q) ≫ q = snd A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have hA := SchemesCurvesNs86.schemes_curves_eq_lem_1260 p
    (lift (𝟙 A.toOver) (toUnit A.toOver ≫ MonObj.one) ≫ inv (lift p q))
    (by rw [Category.assoc, hfst, lift_fst])
  have hB := SchemesCurvesNs86.schemes_curves_eq_lem_1260 q
    (lift (toUnit B.toOver ≫ MonObj.one) (𝟙 B.toOver) ≫ inv (lift p q))
    (by rw [Category.assoc, hsnd, lift_snd])
  refine ⟨SchemesCurvesNs86.schemesCurvesDef_492 p hA, SchemesCurvesNs86.schemesCurvesDef_492 q hB, ?_⟩
  set S := IntermediateField.adjoin K (Set.range (SchemesCurvesNs86.schemesCurvesDef_492 p hA) ∪
    Set.range (SchemesCurvesNs86.schemesCurvesDef_492 q hB))
  have hSA : ∀ x, (SchemesCurvesNs86.schemesCurvesDef_62 p hA).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inl ⟨x, rfl⟩)
  have hSB : ∀ x, (SchemesCurvesNs86.schemesCurvesDef_62 q hB).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inr ⟨x, rfl⟩)
  let a := SchemesCurvesNs86.schemesCurvesDef_542 p hA S hSA
  let b := SchemesCurvesNs86.schemesCurvesDef_542 q hB S hSB
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.SchemesCurvesStruct8))) ⟶ C.toOver :=
    Over.homMk (C.toOver.left.fromSpecStalk (genericPoint _))
      (SchemesCurvesNs86.schemes_curves_eq_lem_2992 C)
  let e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.SchemesCurvesStruct8))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S C.SchemesCurvesStruct8))) (by
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap K S))
        (CommRingCat.ofHom (algebraMap S C.SchemesCurvesStruct8))).symm)
  have key : e ≫ lift a b ≫ inv (lift p q) = g := by
    rw [← cancel_mono (lift p q), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      exact SchemesCurvesNs86.schemes_curves_eq_lem_224 p hA S hSA
    · simp only [Category.assoc, lift_snd]
      apply Over.OverMorphism.ext
      exact SchemesCurvesNs86.schemes_curves_eq_lem_224 q hB S hSB
  have hsurj := hG C.toOver.left S (algebraMap S C.SchemesCurvesStruct8)
    (lift a b ≫ inv (lift p q)).left (congrArg CommaMorphism.left key)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

end Arithmetic2.AbelianHeights.Semiabelian
