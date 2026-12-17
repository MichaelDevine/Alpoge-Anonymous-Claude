import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



section
open CategoryTheory AlgebraicGeometry

theorem scheme_local_ring_eq_lem_3 (R : CommRingCat.{0}) [IsLocalRing R] (g : Spec R ⟶ Spec R)
    (hg : g = 𝟙 _) :
    (Spec R).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R)) trivial ≫
      Scheme.stalkClosedPointTo g = (Scheme.ΓSpecIso R).hom := by
  rw [← Spec.map_id] at hg
  subst hg
  rw [Scheme.germ_stalkClosedPointTo_Spec, Category.comp_id]

theorem alg_hom_of_scheme_lem_7 (X : Scheme.{0}) [IsIntegral X] (y : X) (s : Γ(X, ⊤)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial s) =
      X.presheaf.germ ⊤ (genericPoint X) trivial s :=
  congrArg (fun φ => φ.hom s)
    (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial ((genericPoint_spec X).specializes trivial))

theorem alg_hom_lem_214 {F : Type} [Field F] (C : AuxNs2369 F) (x : C.AuxStruct13) (a : F) :
    algHomDef_4 x.1 (algebraMap F C.field a) a := by
  refine ⟨C.X.presheaf.germ ⊤ x.aux_decl_415 trivial (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)),
    (alg_hom_of_scheme_lem_7 C.X _ _).trans rfl, ?_⟩
  have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of F)).inv a))
    (scheme_local_ring_eq_lem_3 (.of F) (x.1 ≫ C.hom) x.2)
  have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo x.1).hom
    ((Scheme.ΓSpecIso (.of F)).inv a)) (C.hom.germ_stalkMap ⊤ x.aux_decl_415 trivial)
  simp only [Scheme.stalkClosedPointTo_comp] at h1 h3
  exact (h3.symm.trans h1).trans (by simp)

theorem alg_hom_eq_lem_102 {F : Type} [Field F] (C : AuxNs2369 F) :
    schemeDef_143 C.X ≫ C.hom = spec (algebraMap F C.field) := by
  rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of F)).hom), Category.assoc,
    SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality C.hom, schemeDef_143,
    Scheme.fromSpecStalk_toSpecΓ_assoc, spec, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp,
    show CommRingCat.ofHom (algebraMap F C.field) = (Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ _ trivial from rfl, Iso.hom_inv_id_assoc]

end


theorem aux_lem_9245 : auxDef_1198 := by
  intro _ hU hV F _ C
  have hc : ∀ a z, algebraMap F C.field a ∈ aux_sym_5398 z := fun a z =>
    ((hU C.X).2.2 ⊤ trivial
      (C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv a)) z trivial).1
  refine ⟨alg_hom_eq_lem_102 C, hc, fun x f a => ?_⟩
  obtain ⟨φ, hφ, h_step_11021⟩ := (hV C.X F x.1).1
  have hca : φ ⟨_, hc a (aux_sym_234 x.1)⟩ = a := by
    obtain ⟨_, e⟩ := (hφ _ a).1 (alg_hom_lem_214 C x a)
    exact e
  have h_step_17180 : ∀ g, AuxNs4283 x.aux_decl_415 g ↔ ∃ h : g ∈ aux_sym_5398 (aux_sym_234 x.1), φ ⟨g, h⟩ = 0 := by
    intro g
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hg : algebraMap _ C.field b ∈ aux_sym_5398 (aux_sym_234 x.1) := ⟨b, rfl⟩
      refine ⟨hg, not_not.1 fun aux_sym_8036 => ?_⟩
      exact ((hU C.X).1 _ |>.2.2 _ hg).1 ((h_step_11021 ⟨_, hg⟩).1 aux_sym_8036) ⟨b, hb, rfl⟩
    · rintro ⟨hg, e⟩
      by_contra hn
      exact ((h_step_11021 ⟨g, hg⟩).2 (((hU C.X).1 g).2.2 _ hg |>.2 hn)) e
  rw [hφ, h_step_17180]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨sub_mem h (hc a _), ?_⟩
    have : (⟨f - algebraMap F C.field a, sub_mem h (hc a _)⟩ : aux_sym_5398 (aux_sym_234 x.1)) =
      ⟨f, h⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, e, hca, sub_self]
  · rintro ⟨h, e⟩
    have hf : f ∈ aux_sym_5398 (aux_sym_234 x.1) := by simpa using add_mem h (hc a (aux_sym_234 x.1))
    refine ⟨hf, ?_⟩
    have : (⟨f - algebraMap F C.field a, h⟩ : aux_sym_5398 (aux_sym_234 x.1)) =
      ⟨f, hf⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, hca, sub_eq_zero] at e
    exact e

end aux_sym_5167.AuxNs2369.AuxNs409
