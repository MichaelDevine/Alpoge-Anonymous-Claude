module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory Limits IsLocalRing SchemesCurvesPointsNs

namespace SchemesCurvesNs266

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private lemma schemes_curves_eq_lem_418 (V : SchemesCurvesPointsNs k) : V.X.IsSeparated :=
  ⟨by rw [← terminal.comp_from V.toBase]; infer_instance⟩

private def schemesCurvesDef_282 (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates O (algebraMap (V.X.presheaf.stalk x) V.K)) : V.X.presheaf.stalk x →+* O :=
  (algebraMap (V.X.presheaf.stalk x) V.K).codRestrict O h.1

private lemma schemes_curves_prop_lem_680 (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    IsLocalHom (schemesCurvesDef_282 O x h) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal (V.X.presheaf.stalk x) := (mem_maximalIdeal a).2 hna
  have h1 := h.2 a hm
  have h2 := (O.valuation_eq_one_iff (schemesCurvesDef_282 O x h a)).1 ha
  exact (ne_of_lt h1) h2

private def schemesCurvesDef_144 (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates O (algebraMap (V.X.presheaf.stalk x) V.K)) : Spec (CommRingCat.of O) ⟶ V.X :=
  Spec.map (CommRingCat.ofHom (schemesCurvesDef_282 O x h)) ≫ V.X.fromSpecStalk x

private lemma schemes_curves_eq_lem_82 (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    schemesCurvesDef_144 O x h (closedPoint (CommRingCat.of O)) = x := by
  have := schemes_curves_prop_lem_680 O x h
  exact (congrArg (V.X.fromSpecStalk x)
    (Spec_closedPoint (f := CommRingCat.ofHom (schemesCurvesDef_282 O x h)))).trans
      Scheme.fromSpecStalk_closedPoint

private lemma schemes_curves_eq_lem_4018 (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    Spec.map (CommRingCat.ofHom (algebraMap O V.K)) ≫ schemesCurvesDef_144 O x h =
      V.X.fromSpecStalk (genericPoint V.X) := by
  rw [schemesCurvesDef_144, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X).specializes trivial)

end SchemesCurvesNs266

open SchemesCurvesNs266 in
theorem schemes_curves_eq_lem_926 : SchemesCurvesNs266 := by
  intro k _ V O x y hx hy
  have := schemes_curves_eq_lem_418 V
  let S : ValuativeCommSq (terminal.from V.X) :=
    { R := O, K := V.K, i₁ := V.X.fromSpecStalk (genericPoint V.X), i₂ := terminal.from _,
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l₁ : S.commSq.LiftStruct :=
    { l := schemesCurvesDef_144 O x hx, fac_left := schemes_curves_eq_lem_4018 O x hx,
      fac_right := terminal.hom_ext _ _ }
  let l₂ : S.commSq.LiftStruct :=
    { l := schemesCurvesDef_144 O y hy, fac_left := schemes_curves_eq_lem_4018 O y hy,
      fac_right := terminal.hom_ext _ _ }
  have hl : schemesCurvesDef_144 O x hx = schemesCurvesDef_144 O y hy :=
    congrArg (·.l) (Subsingleton.elim l₁ l₂)
  rw [← schemes_curves_eq_lem_82 O x hx, ← schemes_curves_eq_lem_82 O y hy, hl]

end Arithmetic2.CompleteVarieties
