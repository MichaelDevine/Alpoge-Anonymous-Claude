import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



section
open CategoryTheory AlgebraicGeometry

theorem scheme_eq_lem_238 (R : CommRingCat.{0}) [IsLocalRing R] (g : Spec R ⟶ Spec R)
    (hg : g = 𝟙 _) :
    (Spec R).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R)) trivial ≫
      Scheme.stalkClosedPointTo g = (Scheme.ΓSpecIso R).hom := by
  rw [← Spec.map_id] at hg
  subst hg
  rw [Scheme.germ_stalkClosedPointTo_Spec, Category.comp_id]

theorem schemes_curves_eq_of_scheme_lem_918 (X : Scheme.{0}) [IsIntegral X] (y : X) (s : Γ(X, ⊤)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial s) =
      X.presheaf.germ ⊤ (genericPoint X) trivial s :=
  congrArg (fun φ => φ.hom s)
    (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial ((genericPoint_spec X).specializes trivial))

theorem schemes_curves_prop_lem_1642 {F : Type} [Field F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) (a : F) :
    Value2 x.1 (algebraMap F C.field a) a := by
  refine ⟨C.X.presheaf.germ ⊤ x.polynomial_rings_prop_lem_22 trivial (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)),
    (schemes_curves_eq_of_scheme_lem_918 C.X _ _).trans rfl, ?_⟩
  have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of F)).inv a))
    (scheme_eq_lem_238 (.of F) (x.1 ≫ C.hom) x.2)
  have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo x.1).hom
    ((Scheme.ΓSpecIso (.of F)).inv a)) (C.hom.germ_stalkMap ⊤ x.polynomial_rings_prop_lem_22 trivial)
  simp only [Scheme.stalkClosedPointTo_comp] at h1 h3
  exact (h3.symm.trans h1).trans (by simp)

theorem schemes_curves_eq_lem_1000 {F : Type} [Field F] (C : SmoothCurve F) :
    schemeDef_124 C.X ≫ C.hom = spec (algebraMap F C.field) := by
  rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of F)).hom), Category.assoc,
    SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality C.hom, schemeDef_124,
    Scheme.fromSpecStalk_toSpecΓ_assoc, spec, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp,
    show CommRingCat.ofHom (algebraMap F C.field) = (Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ _ trivial from rfl, Iso.hom_inv_id_assoc]

end


theorem schemes_curves_mem_lem_150 : IsCoreArithmeticEqPred228 := by
  intro _ hU hV F _ C
  have hc : ∀ a z, algebraMap F C.field a ∈ localRing z := fun a z =>
    ((hU C.X).2.2 ⊤ trivial
      (C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv a)) z trivial).1
  refine ⟨schemes_curves_eq_lem_1000 C, hc, fun x f a => ?_⟩
  obtain ⟨φ, hφ, h_mem_hyp_892⟩ := (hV C.X F x.1).1
  have hca : φ ⟨_, hc a (sum_eq_lem_44 x.1)⟩ = a := by
    obtain ⟨_, e⟩ := (hφ _ a).1 (schemes_curves_prop_lem_1642 C x a)
    exact e
  have h_mem_hyp_1406 : ∀ g, VanishesAt x.polynomial_rings_prop_lem_22 g ↔ ∃ h : g ∈ localRing (sum_eq_lem_44 x.1), φ ⟨g, h⟩ = 0 := by
    intro g
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hg : algebraMap _ C.field b ∈ localRing (sum_eq_lem_44 x.1) := ⟨b, rfl⟩
      refine ⟨hg, not_not.1 fun coeff_ne_zero_of_val_lem => ?_⟩
      exact ((hU C.X).1 _ |>.2.2 _ hg).1 ((h_mem_hyp_892 ⟨_, hg⟩).1 coeff_ne_zero_of_val_lem) ⟨b, hb, rfl⟩
    · rintro ⟨hg, e⟩
      by_contra hn
      exact ((h_mem_hyp_892 ⟨g, hg⟩).2 (((hU C.X).1 g).2.2 _ hg |>.2 hn)) e
  rw [hφ, h_mem_hyp_1406]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨sub_mem h (hc a _), ?_⟩
    have : (⟨f - algebraMap F C.field a, sub_mem h (hc a _)⟩ : localRing (sum_eq_lem_44 x.1)) =
      ⟨f, h⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, e, hca, sub_self]
  · rintro ⟨h, e⟩
    have hf : f ∈ localRing (sum_eq_lem_44 x.1) := by simpa using add_mem h (hc a (sum_eq_lem_44 x.1))
    refine ⟨hf, ?_⟩
    have : (⟨f - algebraMap F C.field a, h⟩ : localRing (sum_eq_lem_44 x.1)) =
      ⟨f, hf⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, hca, sub_eq_zero] at e
    exact e

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
