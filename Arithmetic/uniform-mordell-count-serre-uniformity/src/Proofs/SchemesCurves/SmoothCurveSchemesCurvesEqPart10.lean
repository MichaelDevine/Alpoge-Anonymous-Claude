import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs774

open CategoryTheory AlgebraicGeometry

lemma schemes_curves_eq_of_scheme_lem_396 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    Spec.map (CommRingCat.ofHom (constants_2 t)) = X.fromSpecStalk (genericPoint X) ≫ t := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rw [← cancel_mono (Scheme.ΓSpecIso _).hom, Scheme.ΓSpecIso_naturality, constants_2,
    CommRingCat.ofHom_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

lemma schemes_curves_prop_of_scheme_lem_658 {X : Scheme.{0}} [IsIntegral X] (x : X)
    (W : ValuationSubring X.functionField) (φ : X.presheaf.stalk x →+* W) [IsLocalHom φ]
    (hφ : W.subtype.comp φ = algebraMap (X.presheaf.stalk x) X.functionField) :
    Dominates W (localRing x : Set X.functionField) := by
  have key : ∀ s, ((φ s : W) : X.functionField) = algebraMap _ _ s := fun s =>
    congrArg (fun g : X.presheaf.stalk x →+* X.functionField => g s) hφ
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    rw [← key]
    exact (φ s).2
  · rintro _ ⟨s, rfl⟩ core_arithmetic_eq_lem_15176
    rw [← key] at core_arithmetic_eq_lem_15176
    have hu : IsUnit (φ s) := (W.valuation_eq_one_iff _).mpr core_arithmetic_eq_lem_15176
    have hs : IsUnit s := IsLocalHom.map_nonunit s hu
    refine ⟨(hs.unit⁻¹ : (X.presheaf.stalk x)ˣ), ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, IsUnit.val_inv_mul, map_one]

lemma schemes_curves_eq_of_scheme_lem_320 {X : Scheme.{0}} [IsIntegral X] (x : X)
    (W : ValuationSubring X.functionField) (h : Dominates W (localRing x : Set X.functionField)) :
    ∃ φ : X.presheaf.stalk x →+* W, IsLocalHom φ ∧
      W.subtype.comp φ = algebraMap (X.presheaf.stalk x) X.functionField := by
  let φ : X.presheaf.stalk x →+* W :=
    (algebraMap (X.presheaf.stalk x) X.functionField).codRestrict W (fun s => h.1 ⟨s, rfl⟩)
  refine ⟨φ, ⟨fun s hs => ?_⟩, rfl⟩
  have core_arithmetic_eq_lem_15176 : W.valuation (algebraMap _ X.functionField s) = 1 := (W.valuation_eq_one_iff _).mp hs
  obtain ⟨s', hs'⟩ := h.2 _ ⟨s, rfl⟩ core_arithmetic_eq_lem_15176
  have h0 : algebraMap (X.presheaf.stalk x) X.functionField s ≠ 0 := by
    intro h0; rw [h0, map_zero] at core_arithmetic_eq_lem_15176; exact zero_ne_one core_arithmetic_eq_lem_15176
  refine IsUnit.of_mul_eq_one s' (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
  rw [map_mul, map_one]
  rw [hs', mul_inv_cancel₀ h0]

lemma schemes_curves_iff_of_scheme_lem_14 {X : Scheme.{0}} [IsIntegral X] (x : X) (W : ValuationSubring X.functionField)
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

end SchemesCurvesNs774

open CategoryTheory AlgebraicGeometry IsLocalRing


theorem SchemesCurvesNs774 : CoreArithmeticNs2600 := by
  intro R _ X _ t _ W hW
  let c : R →+* W := (constants_2 t).codRestrict W hW
  have hc : (algebraMap W X.functionField).comp c = constants_2 t := rfl
  let S : ValuativeCommSq t :=
    { R := W, K := X.functionField, i₁ := X.fromSpecStalk (genericPoint X),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, SchemesCurvesNs774.schemes_curves_eq_of_scheme_lem_396]⟩ }
  have hV : ValuativeCriterion t := by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) t := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := hV S
  let L : S.commSq.LiftStruct := default
  refine ⟨L.l (closedPoint _), ?_, fun y hy => ?_⟩
  · refine SchemesCurvesNs774.schemes_curves_prop_of_scheme_lem_658 _ W (Scheme.stalkClosedPointTo L.l).hom ?_
    refine (SchemesCurvesNs774.schemes_curves_iff_of_scheme_lem_14 _ W _).mp ?_
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact L.fac_left
  · obtain ⟨ψ, h_step_hyp_53316, hψ⟩ := SchemesCurvesNs774.schemes_curves_eq_of_scheme_lem_320 y W hy
    let l' := Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk y
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ l' =
        X.fromSpecStalk (genericPoint X) := (SchemesCurvesNs774.schemes_curves_iff_of_scheme_lem_14 y W (CommRingCat.ofHom ψ)).mpr hψ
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
    have h_finrank_le_hyp_46 : L' = L := Subsingleton.elim _ _
    have : IsLocalHom (CommRingCat.ofHom ψ).hom := h_step_hyp_53316
    have hy' : l' (closedPoint _) = y := by
      change X.fromSpecStalk y (Spec.map (CommRingCat.ofHom ψ) (closedPoint _)) = y
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    rw [← hy']
    exact congrArg (fun M : S.commSq.LiftStruct => M.l (closedPoint _)) h_finrank_le_hyp_46

end Arithmetic2.SmoothCurve
