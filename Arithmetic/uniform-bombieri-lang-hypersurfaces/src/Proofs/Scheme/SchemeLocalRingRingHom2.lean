module
public import Proofs.Scheme.SchemeSheafNumberField10
public import Proofs.Scheme.SchemeSheafNumberField2
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory Limits IsLocalRing AuxNs4790

namespace AuxNs1896

variable {k : Type} [Field k] {V : AuxNs4790 k}

private lemma aux_lem_3549 (V : AuxNs4790 k) : V.X.IsSeparated :=
  ⟨by rw [← terminal.comp_from V.toBase]; infer_instance⟩

private def ringHomAlgHomDef_28 (O : ValuationSubring V.K) (x : V.X)
    (h : AuxNs4911 O (algebraMap (V.X.presheaf.stalk x) V.K)) : V.X.presheaf.stalk x →+* O :=
  (algebraMap (V.X.presheaf.stalk x) V.K).codRestrict O h.1

private lemma of_alg_hom_lem_99 (O : ValuationSubring V.K) (x : V.X)
    (h : AuxNs4911 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    IsLocalHom (ringHomAlgHomDef_28 O x h) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal (V.X.presheaf.stalk x) := (mem_maximalIdeal a).2 hna
  have h1 := h.2 a hm
  have h2 := (O.valuation_eq_one_iff (ringHomAlgHomDef_28 O x h a)).1 ha
  exact (ne_of_lt h1) h2

private def schemeAlgHomDef_6 (O : ValuationSubring V.K) (x : V.X)
    (h : AuxNs4911 O (algebraMap (V.X.presheaf.stalk x) V.K)) : Spec (CommRingCat.of O) ⟶ V.X :=
  Spec.map (CommRingCat.ofHom (ringHomAlgHomDef_28 O x h)) ≫ V.X.fromSpecStalk x

private lemma eq_of_alg_hom_lem_4 (O : ValuationSubring V.K) (x : V.X)
    (h : AuxNs4911 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    schemeAlgHomDef_6 O x h (closedPoint (CommRingCat.of O)) = x := by
  have := of_alg_hom_lem_99 O x h
  exact (congrArg (V.X.fromSpecStalk x)
    (Spec_closedPoint (f := CommRingCat.ofHom (ringHomAlgHomDef_28 O x h)))).trans
      Scheme.fromSpecStalk_closedPoint

private lemma scheme_alg_hom_lem_9 (O : ValuationSubring V.K) (x : V.X)
    (h : AuxNs4911 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    Spec.map (CommRingCat.ofHom (algebraMap O V.K)) ≫ schemeAlgHomDef_6 O x h =
      V.X.fromSpecStalk (genericPoint V.X) := by
  rw [schemeAlgHomDef_6, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X).specializes trivial)

end AuxNs1896

open AuxNs1896 in
theorem aux_lem_7603 : AuxNs1896 := by
  intro k _ V O x y hx hy
  have := aux_lem_3549 V
  let S : ValuativeCommSq (terminal.from V.X) :=
    { R := O, K := V.K, i₁ := V.X.fromSpecStalk (genericPoint V.X), i₂ := terminal.from _,
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l₁ : S.commSq.LiftStruct :=
    { l := schemeAlgHomDef_6 O x hx, fac_left := scheme_alg_hom_lem_9 O x hx,
      fac_right := terminal.hom_ext _ _ }
  let l₂ : S.commSq.LiftStruct :=
    { l := schemeAlgHomDef_6 O y hy, fac_left := scheme_alg_hom_lem_9 O y hy,
      fac_right := terminal.hom_ext _ _ }
  have hl : schemeAlgHomDef_6 O x hx = schemeAlgHomDef_6 O y hy :=
    congrArg (·.l) (Subsingleton.elim l₁ l₂)
  rw [← eq_of_alg_hom_lem_4 O x hx, ← eq_of_alg_hom_lem_4 O y hy, hl]

end aux_sym_5167.AuxNs416
