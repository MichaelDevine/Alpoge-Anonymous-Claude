import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5514

open CategoryTheory AlgebraicGeometry

lemma scheme_eq_lem_26 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    Spec.map (CommRingCat.ofHom (aux_sym_391 t)) = X.fromSpecStalk (genericPoint X) ≫ t := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rw [← cancel_mono (Scheme.ΓSpecIso _).hom, Scheme.ΓSpecIso_naturality, aux_sym_391,
    CommRingCat.ofHom_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

lemma of_scheme_ring_hom_lem_7 {X : Scheme.{0}} [IsIntegral X] (x : X)
    (W : ValuationSubring X.functionField) (φ : X.presheaf.stalk x →+* W) [IsLocalHom φ]
    (hφ : W.subtype.comp φ = algebraMap (X.presheaf.stalk x) X.functionField) :
    AuxNs4911 W (aux_sym_5398 x : Set X.functionField) := by
  have key : ∀ s, ((φ s : W) : X.functionField) = algebraMap _ _ s := fun s =>
    congrArg (fun g : X.presheaf.stalk x →+* X.functionField => g s) hφ
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    rw [← key]
    exact (φ s).2
  · rintro _ ⟨s, rfl⟩ aux_sym_6589
    rw [← key] at aux_sym_6589
    have hu : IsUnit (φ s) := (W.valuation_eq_one_iff _).mpr aux_sym_6589
    have hs : IsUnit s := IsLocalHom.map_nonunit s hu
    refine ⟨(hs.unit⁻¹ : (X.presheaf.stalk x)ˣ), ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, IsUnit.val_inv_mul, map_one]

lemma ring_hom_alg_hom_eq_of_scheme_lem_2 {X : Scheme.{0}} [IsIntegral X] (x : X)
    (W : ValuationSubring X.functionField) (h : AuxNs4911 W (aux_sym_5398 x : Set X.functionField)) :
    ∃ φ : X.presheaf.stalk x →+* W, IsLocalHom φ ∧
      W.subtype.comp φ = algebraMap (X.presheaf.stalk x) X.functionField := by
  let φ : X.presheaf.stalk x →+* W :=
    (algebraMap (X.presheaf.stalk x) X.functionField).codRestrict W (fun s => h.1 ⟨s, rfl⟩)
  refine ⟨φ, ⟨fun s hs => ?_⟩, rfl⟩
  have aux_sym_6589 : W.valuation (algebraMap _ X.functionField s) = 1 := (W.valuation_eq_one_iff _).mp hs
  obtain ⟨s', hs'⟩ := h.2 _ ⟨s, rfl⟩ aux_sym_6589
  have h0 : algebraMap (X.presheaf.stalk x) X.functionField s ≠ 0 := by
    intro h0; rw [h0, map_zero] at aux_sym_6589; exact zero_ne_one aux_sym_6589
  refine IsUnit.of_mul_eq_one s' (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
  rw [map_mul, map_one]
  rw [hs', mul_inv_cancel₀ h0]

lemma aux_iff_lem_1438 {X : Scheme.{0}} [IsIntegral X] (x : X) (W : ValuationSubring X.functionField)
    (φ : X.presheaf.stalk x ⟶ CommRingCat.of W) :
    Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ Spec.map φ ≫
        X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) ↔
      W.subtype.comp φ.hom = algebraMap (X.presheaf.stalk x) X.functionField := by
  have e := Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec X).specializes (Set.mem_univ x))
  rw [← Spec.map_comp_assoc, ← e]
  constructor
  · intro H
    have := Spec.map_injective ((cancel_mono _).1 H)
    exact congrArg CommRingCat.Hom.hom this
  · intro H
    congr 2
    ext s
    exact congrArg (fun g : X.presheaf.stalk x →+* X.functionField => g s) H

end AuxNs5514

open CategoryTheory AlgebraicGeometry IsLocalRing


theorem AuxNs5514 : AuxNs4442 := by
  intro R _ X _ t _ W hW
  let c : R →+* W := (aux_sym_391 t).codRestrict W hW
  have hc : (algebraMap W X.functionField).comp c = aux_sym_391 t := rfl
  let S : ValuativeCommSq t :=
    { R := W, K := X.functionField, i₁ := X.fromSpecStalk (genericPoint X),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, AuxNs5514.scheme_eq_lem_26]⟩ }
  have hV : ValuativeCriterion t := by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) t := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := hV S
  let L : S.commSq.LiftStruct := default
  refine ⟨L.l (closedPoint _), ?_, fun y hy => ?_⟩
  · refine AuxNs5514.of_scheme_ring_hom_lem_7 _ W (Scheme.stalkClosedPointTo L.l).hom ?_
    refine (AuxNs5514.aux_iff_lem_1438 _ W _).mp ?_
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact L.fac_left
  · obtain ⟨ψ, h_step_47212, hψ⟩ := AuxNs5514.ring_hom_alg_hom_eq_of_scheme_lem_2 y W hy
    let l' := Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk y
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ l' =
        X.fromSpecStalk (genericPoint X) := (AuxNs5514.aux_iff_lem_1438 y W (CommRingCat.ofHom ψ)).mpr hψ
    have h2 : l' ≫ t = Spec.map (CommRingCat.ofHom c) := by
      obtain ⟨a, ha⟩ : ∃ a, Spec.map a = l' ≫ t := ⟨_, Spec.map_preimage _⟩
      have e : Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ Spec.map a =
          Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫
            Spec.map (CommRingCat.ofHom c) := by
        rw [ha, ← Category.assoc, h1]; exact S.commSq.w
      rw [← Spec.map_comp, ← Spec.map_comp] at e
      have e' := Spec.map_injective e
      rw [← ha]
      congr 1
      ext r
      exact congrArg (fun g => g.hom r) e'
    let L' : S.commSq.LiftStruct := ⟨l', h1, h2⟩
    have h_step_14446 : L' = L := Subsingleton.elim _ _
    have : IsLocalHom (CommRingCat.ofHom ψ).hom := h_step_47212
    have hy' : l' (closedPoint _) = y := by
      change X.fromSpecStalk y (Spec.map (CommRingCat.ofHom ψ) (closedPoint _)) = y
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    rw [← hy']
    exact congrArg (fun M : S.commSq.LiftStruct => M.l (closedPoint _)) h_step_14446

end aux_sym_5167.AuxNs2369
