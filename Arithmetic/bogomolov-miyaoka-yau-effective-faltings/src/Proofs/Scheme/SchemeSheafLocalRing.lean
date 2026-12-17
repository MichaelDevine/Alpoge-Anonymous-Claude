import Proofs.Scheme.SchemeSheafIdeal
import Proofs.Scheme.SchemeRingHomCompactNonempty

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem scheme_of_subalgebra_lem (A : Subalgebra k K) (q : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (aux_decl_903 K) ⤳ q := by
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ q).mp ?_
  intro a ha
  have ha' : A.val.toRingHom a ∈ IsLocalRing.maximalIdeal K := ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at ha'
  have : a = 0 := Subtype.ext ha'
  rw [this]
  exact q.asIdeal.zero_mem

theorem scheme_of_subalgebra_lem_2 (A : Subalgebra k K) :
    auxDef_704 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  fun q => scheme_of_subalgebra_lem A q

theorem injective_of_scheme_lem_3 {X : Scheme.{0}} [IsIntegral X] {x y : X} (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] at hs
  have ha : a = 0 :=
    germ_injective_of_isIntegral X y (h.mem_open U.isOpen hxU) (by rw [hs, map_zero])
  rw [ha, map_zero]

theorem eq_of_scheme_lem_405 {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : auxDef_704 η) : closure {η.base (aux_decl_903 K)} = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x => specializes_iff_mem_closure.mp (hη x)

theorem localization_alg_hom_eq_lem_7 (y : K) :
    idealLocalizationRingHomDef_4 (algebraMap K (Localization.AtPrime (aux_decl_903 K).asIdeal) y) = y :=
  IsLocalization.lift_eq _ _

theorem scheme_of_subalgebra_lem_4 (A : Subalgebra k K) (q : PrimeSpectrum A)
    (s : (Spec (CommRingCat.of A)).presheaf.stalk q) :
    localizationRingHomSubalgebraDef A q ((Spec.stalkIso (CommRingCat.of A) q).hom s) =
      schemeRingHomDef_15 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (scheme_of_subalgebra_lem_2 A) q s := by
  suffices H : localizationRingHomSubalgebraDef A q = (schemeRingHomDef_15 (Spec.map (CommRingCat.ofHom A.val.toRingHom))
      (scheme_of_subalgebra_lem_2 A) q).comp (Spec.stalkIso (CommRingCat.of A) q).inv.hom by
    rw [H, RingHom.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  refine IsLocalization.ringHom_ext q.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  rw [RingHom.comp_apply, alg_hom_eq_of_subalgebra_lem_5, RingHom.comp_apply, RingHom.comp_apply]
  set φ := CommRingCat.ofHom A.val.toRingHom
  set u := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
  have h1 : (Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u :=
    congrArg (fun g => g.hom a) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q))
  have h2 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (scheme_of_subalgebra_lem_2 A q)).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (aux_decl_903 K)) trivial).hom u :=
    congrArg (fun g => g.hom u)
      (TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
        (show q ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (scheme_of_subalgebra_lem_2 A q))
  have h3 := Scheme.localRingHom_comp_stalkIso_apply φ (aux_decl_903 K)
    (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (aux_decl_903 K)) trivial).hom u)
  have h4 : (Spec.stalkIso (CommRingCat.of A) (PrimeSpectrum.comap φ.hom (aux_decl_903 K))).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (aux_decl_903 K)) trivial).hom u) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u) :=
    congrArg (fun g => g.hom u) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A)
      (x := PrimeSpectrum.comap φ.hom (aux_decl_903 K)))
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u = a :=
    congrArg (fun g => g.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  change (a : K) = idealLocalizationRingHomDef_4 ((Spec.stalkIso (CommRingCat.of K) (aux_decl_903 K)).hom.hom
    (((Spec.map φ).stalkMap (aux_decl_903 K)).hom
      (((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (scheme_of_subalgebra_lem_2 A q)).hom
        ((Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a)))))
  erw [h1, h2, ← h3, Iso.inv_hom_id_apply, h4, h5, Localization.localRingHom_to_map]
  exact (localization_alg_hom_eq_lem_7 _).symm

theorem of_scheme_lem_389 {Y : AuxNs400 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X}
    (hι : schemeAlgHomDef_12 Y f η ι) : auxDef_704 η := by
  obtain ⟨hb, hcov, -⟩ := hι
  intro x
  obtain ⟨b, q, rfl⟩ := hcov x
  rw [← (hb b).2.2, Scheme.Hom.comp_apply]
  exact (ι b).base.hom.map_specializes (scheme_of_subalgebra_lem (Y.aux_sym_7565 b) q)

theorem of_scheme_lem_491 {Y : AuxNs400 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X} (hι : schemeAlgHomDef_12 Y f η ι) : IsIntegral X := by
  have hgen := of_scheme_lem_389 hι
  obtain ⟨-, -, h_step_23599, -⟩ := SchemeRingHomNs2.nonempty_of_scheme_lem_6 (Y := Y) (f := f) ⟨ι, η, hι⟩
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← eq_of_scheme_lem_405 hgen]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem injective_of_scheme_lem {X : Scheme.{0}} [IsIntegral X] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : auxDef_704 η) (x : X) : Function.Injective (schemeRingHomDef_15 η hη x) := by
  have h_step_16375 : IsField (X.presheaf.stalk (η.base (aux_decl_903 K))) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by
      simp [eq_of_scheme_lem_405 hη, irreducibleComponents_eq_singleton])
  let _ := h_step_16375.toField
  have h1 : Function.Injective
      (idealLocalizationRingHomDef_4.comp (η.stalkMap (aux_decl_903 K) ≫ (Spec.stalkIso _ _).hom).hom) :=
    RingHom.injective _
  exact h1.comp (injective_of_scheme_lem_3 (hη x))

theorem eq_of_scheme_lem_279 {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : auxDef_704 η) (aux_sym_600 : auxDef_704 η') (h : η' ≫ π = η)
    (x' : X') (r : X.presheaf.stalk (π.base x')) :
    schemeRingHomDef_15 η' aux_sym_600 x' ((π.stalkMap x').hom r) = schemeRingHomDef_15 η hη (π.base x') r := by
  subst h
  have key : X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (aux_decl_903 K) =
      π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (aux_sym_600 x') ≫ η'.stalkMap (aux_decl_903 K) := by
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc]
    exact (congrArg (· ≫ η'.stalkMap (aux_decl_903 K))
      (Scheme.Hom.stalkSpecializes_stalkMap π _ _ (aux_sym_600 x'))).trans (Category.assoc _ _ _)
  change idealLocalizationRingHomDef_4 ((π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (aux_sym_600 x') ≫
      η'.stalkMap (aux_decl_903 K) ≫ (Spec.stalkIso _ _).hom).hom r) =
    idealLocalizationRingHomDef_4 ((X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (aux_decl_903 K) ≫
      (Spec.stalkIso _ _).hom).hom r)
  rw [← Category.assoc (X.presheaf.stalkSpecializes _), key]
  simp only [Category.assoc]

theorem localization_ring_hom_eq_of_scheme_lem {Y : AuxNs400 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X}
    (hι : schemeAlgHomDef_12 Y f η ι) (hη : auxDef_704 η) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.aux_sym_7565 b))
    (x : X) (hx : (ι b).base q = x) : ∃ e : X.presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal,
      ∀ r, localizationRingHomSubalgebraDef (Y.aux_sym_7565 b) q (e r) = schemeRingHomDef_15 η hη x r := by
  subst hx
  obtain ⟨hb, -, -⟩ := hι
  have := (hb b).1
  have : IsIso ((ι b).stalkMap q) :=
    (fun y => (inferInstance : IsIso ((ι b).stalkMap y))) q
  refine ⟨(asIso ((ι b).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (Y.aux_sym_7565 b)) q).commRingCatIsoToRingEquiv, fun r => ?_⟩
  rw [← eq_of_scheme_lem_279 (ι b) hη (scheme_of_subalgebra_lem_2 (Y.aux_sym_7565 b)) (hb b).2.2 q r]
  exact scheme_of_subalgebra_lem_4 (Y.aux_sym_7565 b) q _

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109
