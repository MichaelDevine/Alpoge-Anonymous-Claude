import Proofs.SchemesCurves.SchemesCurvesNs440SchemePred14
import Proofs.SchemesCurves.HyperbolicSchemeStruct56

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.SchemesCurvesNs440

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem schemes_curves_prop_of_prime_lem_2 (A : Subalgebra k K) (q : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (schemeDef_232 K) ⤳ q := by
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ q).mp ?_
  intro a ha
  have ha' : A.val.toRingHom a ∈ IsLocalRing.maximalIdeal K := ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at ha'
  have : a = 0 := Subtype.ext ha'
  rw [this]
  exact q.asIdeal.zero_mem

theorem schemes_curves_prop_lem_1200 (A : Subalgebra k K) :
    IsIdealPrimeSchemeEqPred (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  fun q => schemes_curves_prop_of_prime_lem_2 A q

theorem inj_prop_of_scheme_lem_4 {X : Scheme.{0}} [IsIntegral X] {x y : X} (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] at hs
  have ha : a = 0 :=
    germ_injective_of_isIntegral X y (h.mem_open U.isOpen hxU) (by rw [hs, map_zero])
  rw [ha, map_zero]

theorem schemes_curves_eq_of_scheme_lem_898 {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : IsIdealPrimeSchemeEqPred η) : closure {η.base (schemeDef_232 K)} = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x => specializes_iff_mem_closure.mp (hη x)

theorem ideal_prime_eq_lem_36 (y : K) :
    idealPrimeDef_10 (algebraMap K (Localization.AtPrime (schemeDef_232 K).asIdeal) y) = y :=
  IsLocalization.lift_eq _ _

theorem schemes_curves_eq_of_prime_lem_10 (A : Subalgebra k K) (q : PrimeSpectrum A)
    (s : (Spec (CommRingCat.of A)).presheaf.stalk q) :
    idealPrimePrimeDef A q ((Spec.stalkIso (CommRingCat.of A) q).hom s) =
      schemeDef_114 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (schemes_curves_prop_lem_1200 A) q s := by
  suffices H : idealPrimePrimeDef A q = (schemeDef_114 (Spec.map (CommRingCat.ofHom A.val.toRingHom))
      (schemes_curves_prop_lem_1200 A) q).comp (Spec.stalkIso (CommRingCat.of A) q).inv.hom by
    rw [H, RingHom.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  refine IsLocalization.ringHom_ext q.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  rw [RingHom.comp_apply, schemes_curves_eq_of_prime_lem_8, RingHom.comp_apply, RingHom.comp_apply]
  set φ := CommRingCat.ofHom A.val.toRingHom
  set u := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
  have h1 : (Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u :=
    congrArg (fun g => g.hom a) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q))
  have h2 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (schemes_curves_prop_lem_1200 A q)).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (schemeDef_232 K)) trivial).hom u :=
    congrArg (fun g => g.hom u)
      (TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
        (show q ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (schemes_curves_prop_lem_1200 A q))
  have h3 := Scheme.localRingHom_comp_stalkIso_apply φ (schemeDef_232 K)
    (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (schemeDef_232 K)) trivial).hom u)
  have h4 : (Spec.stalkIso (CommRingCat.of A) (PrimeSpectrum.comap φ.hom (schemeDef_232 K))).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (schemeDef_232 K)) trivial).hom u) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u) :=
    congrArg (fun g => g.hom u) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A)
      (x := PrimeSpectrum.comap φ.hom (schemeDef_232 K)))
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u = a :=
    congrArg (fun g => g.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  change (a : K) = idealPrimeDef_10 ((Spec.stalkIso (CommRingCat.of K) (schemeDef_232 K)).hom.hom
    (((Spec.map φ).stalkMap (schemeDef_232 K)).hom
      (((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (schemes_curves_prop_lem_1200 A q)).hom
        ((Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a)))))
  erw [h1, h2, ← h3, Iso.inv_hom_id_apply, h4, h5, Localization.localRingHom_to_map]
  exact (ideal_prime_eq_lem_36 _).symm

theorem schemes_curves_prop_of_scheme_lem_646 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X}
    (hι : IsSchemePropPred14 Y f η ι) : IsIdealPrimeSchemeEqPred η := by
  obtain ⟨hb, hcov, -⟩ := hι
  intro x
  obtain ⟨b, q, rfl⟩ := hcov x
  rw [← (hb b).2.2, Scheme.Hom.comp_apply]
  exact (ι b).base.hom.map_specializes (schemes_curves_prop_of_prime_lem_2 (Y.artin_galois_eq_lem_7100 b) q)

theorem schemes_curves_prop_of_scheme_lem_804 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X} (hι : IsSchemePropPred14 Y f η ι) : IsIntegral X := by
  have hgen := schemes_curves_prop_of_scheme_lem_646 hι
  obtain ⟨-, -, h_step_hyp_26672, -⟩ := SchemesCurvesNs306.SchemeStruct56 (Y := Y) (f := f) ⟨ι, η, hι⟩
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← schemes_curves_eq_of_scheme_lem_898 hgen]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem inj_prop_of_scheme_lem {X : Scheme.{0}} [IsIntegral X] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : IsIdealPrimeSchemeEqPred η) (x : X) : Function.Injective (schemeDef_114 η hη x) := by
  have h_step_hyp_18522 : IsField (X.presheaf.stalk (η.base (schemeDef_232 K))) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by
      simp [schemes_curves_eq_of_scheme_lem_898 hη, irreducibleComponents_eq_singleton])
  let _ := h_step_hyp_18522.toField
  have h1 : Function.Injective
      (idealPrimeDef_10.comp (η.stalkMap (schemeDef_232 K) ≫ (Spec.stalkIso _ _).hom).hom) :=
    RingHom.injective _
  exact h1.comp (inj_prop_of_scheme_lem_4 (hη x))

theorem schemes_curves_eq_of_scheme_lem_600 {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : IsIdealPrimeSchemeEqPred η) (val_fld_128 : IsIdealPrimeSchemeEqPred η') (h : η' ≫ π = η)
    (x' : X') (r : X.presheaf.stalk (π.base x')) :
    schemeDef_114 η' val_fld_128 x' ((π.stalkMap x').hom r) = schemeDef_114 η hη (π.base x') r := by
  subst h
  have key : X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (schemeDef_232 K) =
      π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (val_fld_128 x') ≫ η'.stalkMap (schemeDef_232 K) := by
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc]
    exact (congrArg (· ≫ η'.stalkMap (schemeDef_232 K))
      (Scheme.Hom.stalkSpecializes_stalkMap π _ _ (val_fld_128 x'))).trans (Category.assoc _ _ _)
  change idealPrimeDef_10 ((π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (val_fld_128 x') ≫
      η'.stalkMap (schemeDef_232 K) ≫ (Spec.stalkIso _ _).hom).hom r) =
    idealPrimeDef_10 ((X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (schemeDef_232 K) ≫
      (Spec.stalkIso _ _).hom).hom r)
  rw [← Category.assoc (X.presheaf.stalkSpecializes _), key]
  simp only [Category.assoc]

theorem ideal_prime_eq_of_scheme_lem_2 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X}
    (hι : IsSchemePropPred14 Y f η ι) (hη : IsIdealPrimeSchemeEqPred η) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b))
    (x : X) (hx : (ι b).base q = x) : ∃ e : X.presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal,
      ∀ r, idealPrimePrimeDef (Y.artin_galois_eq_lem_7100 b) q (e r) = schemeDef_114 η hη x r := by
  subst hx
  obtain ⟨hb, -, -⟩ := hι
  have := (hb b).1
  have : IsIso ((ι b).stalkMap q) :=
    (fun y => (inferInstance : IsIso ((ι b).stalkMap y))) q
  refine ⟨(asIso ((ι b).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) q).commRingCatIsoToRingEquiv, fun r => ?_⟩
  rw [← schemes_curves_eq_of_scheme_lem_600 (ι b) hη (schemes_curves_prop_lem_1200 (Y.artin_galois_eq_lem_7100 b)) (hb b).2.2 q r]
  exact schemes_curves_eq_of_prime_lem_10 (Y.artin_galois_eq_lem_7100 b) q _

end Arithmetic2.Hyperbolic.Log2.SchemesCurvesNs440
