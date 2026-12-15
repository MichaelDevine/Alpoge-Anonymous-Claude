import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs258

open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X]

theorem inj (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem val_iff_lem_2 (x : X) (a : X.presheaf.stalk x) :
    IsUnit a ↔ IsUnitAt x (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have h1 : algebraMap (X.presheaf.stalk x) X.functionField a *
        algebraMap (X.presheaf.stalk x) X.functionField b = 1 := by
      rw [← map_mul, hb, map_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1, ⟨a, rfl⟩, ⟨b, ?_⟩⟩
    exact (eq_inv_of_mul_eq_one_right h1).symm ▸ rfl
  · rintro ⟨coeff_ne_zero_of_val_lem, -, ⟨b, hb⟩⟩
    refine IsUnit.of_mul_eq_one b (inj x ?_)
    rw [map_mul, map_one, hb, mul_inv_cancel₀ coeff_ne_zero_of_val_lem]

noncomputable def absDef_28 (x : X) : X.presheaf.stalk x ≃+* localRing x :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ h => inj x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem schemes_curves_eq_lem_20 (x : X) (a : X.presheaf.stalk x) :
    (absDef_28 x a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a := rfl

theorem schemes_curves_mem_lem_180 {K K' : Type} [Field K] [Field K'] (σ : K →+* K') : IsLocalHom σ :=
  ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩

theorem schemes_curves_eq_lem_2740 (U : X.Opens) (h : genericPoint X ∈ U) (x : X) (hx : x ∈ U)
    (a : Γ(X, U)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx _ a

omit [IsIntegral X] in
theorem scheme_eq_lem_90 {L : Type} [Field L] (q₁ q₂ : Spec (.of L) ⟶ X) (e : q₁ = q₂) (U : X.Opens)
    (h₁ : sum_eq_lem_44 q₁ ∈ U) (h₂ : sum_eq_lem_44 q₂ ∈ U) :
    X.presheaf.germ U _ h₁ ≫ Scheme.stalkClosedPointTo q₁ =
      X.presheaf.germ U _ h₂ ≫ Scheme.stalkClosedPointTo q₂ := by
  subst e; rfl

theorem schemes_curves_iff_of_scheme_lem_10 {L : Type} [Field L] (q : Spec (.of L) ⟶ X) (x : X)
    (ψ : X.presheaf.stalk x ⟶ CommRingCat.of L) (hx : sum_eq_lem_44 q = x)
    (hψ : ∀ (U : X.Opens) (hU : sum_eq_lem_44 q ∈ U),
      X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo q = X.presheaf.germ U x (hx ▸ hU) ≫ ψ)
    (f : X.functionField) (z : L) :
    Value2 q f z ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = f ∧ ψ a = z := by
  subst hx
  have : Scheme.stalkClosedPointTo q = ψ :=
    TopCat.Presheaf.stalk_hom_ext _ fun U hU => hψ U hU
  simp only [Value2, this]

theorem ideal_exists_of_prime_lem : SchemesCurvesNs258 := by
  intro X _ L _ p
  have zmodDef_48 : ∀ f z, Value2 p f z ↔ ∃ a : X.presheaf.stalk (sum_eq_lem_44 p),
      algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · let e := absDef_28 (sum_eq_lem_44 p)
    refine ⟨(Scheme.stalkClosedPointTo p).hom.comp e.symm.toRingHom, ?_, ?_⟩
    · intro f z
      rw [zmodDef_48]
      constructor
      · rintro ⟨a, rfl, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        have : (⟨_, ⟨a, rfl⟩⟩ : localRing (sum_eq_lem_44 p)) = e a := rfl
        simp [this]
      · rintro ⟨h, rfl⟩
        refine ⟨e.symm ⟨f, h⟩, ?_, rfl⟩
        rw [← schemes_curves_eq_lem_20, RingEquiv.apply_symm_apply]
    · intro f
      have hf : f.1 = algebraMap _ X.functionField (e.symm f) := by
        rw [← schemes_curves_eq_lem_20, RingEquiv.apply_symm_apply]
      rw [hf, ← val_iff_lem_2, RingHom.comp_apply, ← isUnit_iff_ne_zero]
      exact isUnit_map_iff _ _
  · intro U h a z hx
    rw [zmodDef_48]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨hx, congrArg _ (inj _ ?_)⟩
      rw [hb, schemes_curves_eq_lem_2740 U h _ hx]
    · rintro ⟨hx', rfl⟩
      exact ⟨_, schemes_curves_eq_lem_2740 U h _ hx' a, rfl⟩
  · intro L' _ σ
    have : IsLocalHom σ := schemes_curves_mem_lem_180 σ
    have : IsLocalHom (CommRingCat.ofHom σ).hom := schemes_curves_mem_lem_180 σ
    have matrix_linear_exists_lem_288 : sum_eq_lem_44 (spec σ ≫ p) = sum_eq_lem_44 p :=
      (Scheme.Hom.comp_apply (spec σ) p _).trans (congrArg p Spec_closedPoint)
    refine ⟨matrix_linear_exists_lem_288, fun f z' => ?_⟩
    have : IsLocalHom (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ).hom :=
      CommRingCat.isLocalHom_comp _ _
    have heq : spec σ ≫ p =
        Spec.map (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) ≫
          X.fromSpecStalk (sum_eq_lem_44 p) := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    rw [schemes_curves_iff_of_scheme_lem_10 (spec σ ≫ p) (sum_eq_lem_44 p)
      (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) matrix_linear_exists_lem_288
      (fun U hU => (scheme_eq_lem_90 _ _ heq U hU (heq ▸ hU)).trans
        (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U _))]
    simp only [zmodDef_48]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl, rfl⟩

end SchemesCurvesNs258


theorem PolynomialRingsPolyNs2 : IsCoreArithmeticEqPred1970 := by
  exact fun _ _ => SchemesCurvesNs258.ideal_exists_of_prime_lem

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
