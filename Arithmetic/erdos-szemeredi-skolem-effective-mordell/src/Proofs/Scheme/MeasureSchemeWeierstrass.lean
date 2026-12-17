import Proofs.Scheme.MeasureIntegralScheme3

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace AuxNs738

open Limits

variable {K : Type} [Field K]

theorem scheme_alg_hom_lem_6 (A : AuxNs6036 K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.auxDef_212)) := by
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  rw [show CommRingCat.ofHom (algebraMap K A.auxDef_212) = (Scheme.ΓSpecIso (.of K)).inv ≫
    A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ from rfl, Iso.hom_inv_id_assoc]

theorem eq_of_scheme_lem_347 {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)


theorem aux_eq_lem_5144 {A C : AuxNs6036 K} (p : C.toOver ⟶ A.toOver)
    (s : A.toOver ⟶ C.toOver) (hs : s ≫ p = 𝟙 _) :
    p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left := by
  apply eq_of_scheme_lem_347
  intro y
  refine ⟨s.left y, ?_⟩
  change (s.left ≫ p.left) y = y
  rw [← Over.comp_left, hs]
  rfl

def auxDef_548 {A C : AuxNs6036 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.toOver.left.functionField ⟶ C.toOver.left.functionField :=
  A.toOver.left.presheaf.stalkSpecializes (specializes_of_eq h) ≫ p.left.stalkMap _

theorem scheme_lem_16 {A C : AuxNs6036 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    Spec.map (auxDef_548 p h) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [auxDef_548, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem alg_hom_lem_204 {A C : AuxNs6036 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    CommRingCat.ofHom (algebraMap K A.auxDef_212) ≫ auxDef_548 p h =
      CommRingCat.ofHom (algebraMap K C.auxDef_212) := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← scheme_alg_hom_lem_6, ← scheme_alg_hom_lem_6, ← Category.assoc,
    scheme_lem_16, Category.assoc, Over.w p]

def algHomDef_152 {A C : AuxNs6036 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.auxDef_212 →ₐ[K] C.auxDef_212 where
  toRingHom := (auxDef_548 p h).hom
  commutes' r := congrArg (fun f => f.hom r) (alg_hom_lem_204 p h)

theorem scheme_alg_hom_of_intermediate_field_lem {A C : AuxNs6036 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.auxDef_212) (hS : ∀ x, (auxDef_548 p h).hom x ∈ S) :
    Spec.map (CommRingCat.ofHom (algebraMap S C.auxDef_212)) ≫
      Spec.map (CommRingCat.ofHom ((auxDef_548 p h).hom.codRestrict S hS)) ≫
        A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [← Spec.map_comp_assoc, ← scheme_lem_16 p h]
  rfl

def schemeIntermediateFieldAlgHomDef {A C : AuxNs6036 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.auxDef_212) (hS : ∀ x, (auxDef_548 p h).hom x ∈ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) ⟶ A.toOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      ((auxDef_548 p h).hom.codRestrict S hS)) ≫
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) (by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap K S))
      rw [Category.assoc, scheme_alg_hom_lem_6, ← Spec.map_comp]
      congr 1
      ext r
      exact (algHomDef_152 p h).commutes r)

end AuxNs738

theorem AuxNs738 : auxDef_6799 := by
  intro hG K _ A B C p q hpq
  have hfst : inv (lift p q) ≫ p = fst A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_fst]
  have hsnd : inv (lift p q) ≫ q = snd A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have hA := AuxNs738.aux_eq_lem_5144 p
    (lift (𝟙 A.toOver) (toUnit A.toOver ≫ MonObj.one) ≫ inv (lift p q))
    (by rw [Category.assoc, hfst, lift_fst])
  have hB := AuxNs738.aux_eq_lem_5144 q
    (lift (toUnit B.toOver ≫ MonObj.one) (𝟙 B.toOver) ≫ inv (lift p q))
    (by rw [Category.assoc, hsnd, lift_snd])
  refine ⟨AuxNs738.algHomDef_152 p hA, AuxNs738.algHomDef_152 q hB, ?_⟩
  set S := IntermediateField.adjoin K (Set.range (AuxNs738.algHomDef_152 p hA) ∪
    Set.range (AuxNs738.algHomDef_152 q hB))
  have hSA : ∀ x, (AuxNs738.auxDef_548 p hA).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inl ⟨x, rfl⟩)
  have hSB : ∀ x, (AuxNs738.auxDef_548 q hB).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inr ⟨x, rfl⟩)
  let a := AuxNs738.schemeIntermediateFieldAlgHomDef p hA S hSA
  let b := AuxNs738.schemeIntermediateFieldAlgHomDef q hB S hSB
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.auxDef_212))) ⟶ C.toOver :=
    Over.homMk (C.toOver.left.fromSpecStalk (genericPoint _))
      (AuxNs738.scheme_alg_hom_lem_6 C)
  let e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.auxDef_212))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S C.auxDef_212))) (by
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap K S))
        (CommRingCat.ofHom (algebraMap S C.auxDef_212))).symm)
  have key : e ≫ lift a b ≫ inv (lift p q) = g := by
    rw [← cancel_mono (lift p q), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      exact AuxNs738.scheme_alg_hom_of_intermediate_field_lem p hA S hSA
    · simp only [Category.assoc, lift_snd]
      apply Over.OverMorphism.ext
      exact AuxNs738.scheme_alg_hom_of_intermediate_field_lem q hB S hSB
  have hsurj := hG C.toOver.left S (algebraMap S C.auxDef_212)
    (lift a b ≫ inv (lift p q)).left (congrArg CommaMorphism.left key)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

end aux_sym_5167.aux_sym_6953.aux_sym_8254
