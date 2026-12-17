import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs1781

open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X]

theorem inj (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem aux_iff_lem_14 (x : X) (a : X.presheaf.stalk x) :
    IsUnit a ↔ AuxNs5534 x (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have h1 : algebraMap (X.presheaf.stalk x) X.functionField a *
        algebraMap (X.presheaf.stalk x) X.functionField b = 1 := by
      rw [← map_mul, hb, map_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1, ⟨a, rfl⟩, ⟨b, ?_⟩⟩
    exact (eq_inv_of_mul_eq_one_right h1).symm ▸ rfl
  · rintro ⟨aux_sym_8036, -, ⟨b, hb⟩⟩
    refine IsUnit.of_mul_eq_one b (inj x ?_)
    rw [map_mul, map_one, hb, mul_inv_cancel₀ aux_sym_8036]

noncomputable def aux_decl_377 (x : X) : X.presheaf.stalk x ≃+* aux_sym_5398 x :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ h => inj x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem alg_hom_eq_lem_5 (x : X) (a : X.presheaf.stalk x) :
    (aux_decl_377 x a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a := rfl

theorem of_ring_hom_lem_81 {K K' : Type} [Field K] [Field K'] (σ : K →+* K') : IsLocalHom σ :=
  ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩

theorem alg_hom_lem_148 (U : X.Opens) (h : genericPoint X ∈ U) (x : X) (hx : x ∈ U)
    (a : Γ(X, U)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx _ a

omit [IsIntegral X] in
theorem scheme_lem_34 {L : Type} [Field L] (q₁ q₂ : Spec (.of L) ⟶ X) (e : q₁ = q₂) (U : X.Opens)
    (h₁ : aux_sym_234 q₁ ∈ U) (h₂ : aux_sym_234 q₂ ∈ U) :
    X.presheaf.germ U _ h₁ ≫ Scheme.stalkClosedPointTo q₁ =
      X.presheaf.germ U _ h₂ ≫ Scheme.stalkClosedPointTo q₂ := by
  subst e; rfl

theorem alg_hom_iff_of_scheme_lem_3 {L : Type} [Field L] (q : Spec (.of L) ⟶ X) (x : X)
    (ψ : X.presheaf.stalk x ⟶ CommRingCat.of L) (hx : aux_sym_234 q = x)
    (hψ : ∀ (U : X.Opens) (hU : aux_sym_234 q ∈ U),
      X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo q = X.presheaf.germ U x (hx ▸ hU) ≫ ψ)
    (f : X.functionField) (z : L) :
    algHomDef_4 q f z ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = f ∧ ψ a = z := by
  subst hx
  have : Scheme.stalkClosedPointTo q = ψ :=
    TopCat.Presheaf.stalk_hom_ext _ fun U hU => hψ U hU
  simp only [algHomDef_4, this]

theorem aux_decl_21 : AuxNs1781 := by
  intro X _ L _ p
  have aux_sym_1515 : ∀ f z, algHomDef_4 p f z ↔ ∃ a : X.presheaf.stalk (aux_sym_234 p),
      algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · let e := aux_decl_377 (aux_sym_234 p)
    refine ⟨(Scheme.stalkClosedPointTo p).hom.comp e.symm.toRingHom, ?_, ?_⟩
    · intro f z
      rw [aux_sym_1515]
      constructor
      · rintro ⟨a, rfl, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        have : (⟨_, ⟨a, rfl⟩⟩ : aux_sym_5398 (aux_sym_234 p)) = e a := rfl
        simp [this]
      · rintro ⟨h, rfl⟩
        refine ⟨e.symm ⟨f, h⟩, ?_, rfl⟩
        rw [← alg_hom_eq_lem_5, RingEquiv.apply_symm_apply]
    · intro f
      have hf : f.1 = algebraMap _ X.functionField (e.symm f) := by
        rw [← alg_hom_eq_lem_5, RingEquiv.apply_symm_apply]
      rw [hf, ← aux_iff_lem_14, RingHom.comp_apply, ← isUnit_iff_ne_zero]
      exact isUnit_map_iff _ _
  · intro U h a z hx
    rw [aux_sym_1515]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨hx, congrArg _ (inj _ ?_)⟩
      rw [hb, alg_hom_lem_148 U h _ hx]
    · rintro ⟨hx', rfl⟩
      exact ⟨_, alg_hom_lem_148 U h _ hx' a, rfl⟩
  · intro L' _ σ
    have : IsLocalHom σ := of_ring_hom_lem_81 σ
    have : IsLocalHom (CommRingCat.ofHom σ).hom := of_ring_hom_lem_81 σ
    have aux_sym_2202 : aux_sym_234 (spec σ ≫ p) = aux_sym_234 p :=
      (Scheme.Hom.comp_apply (spec σ) p _).trans (congrArg p Spec_closedPoint)
    refine ⟨aux_sym_2202, fun f z' => ?_⟩
    have : IsLocalHom (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ).hom :=
      CommRingCat.isLocalHom_comp _ _
    have heq : spec σ ≫ p =
        Spec.map (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) ≫
          X.fromSpecStalk (aux_sym_234 p) := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    rw [alg_hom_iff_of_scheme_lem_3 (spec σ ≫ p) (aux_sym_234 p)
      (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) aux_sym_2202
      (fun U hU => (scheme_lem_34 _ _ heq U hU (heq ▸ hU)).trans
        (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U _))]
    simp only [aux_sym_1515]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl, rfl⟩

end AuxNs1781


theorem AuxNs3993 : auxDef_9320 := by
  exact fun _ _ => AuxNs1781.aux_decl_21

end aux_sym_5167.AuxNs2369.AuxNs409
