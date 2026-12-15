import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs2140

open CategoryTheory AlgebraicGeometry

lemma schemes_curves_eq_of_scheme_lem_1180 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    X.fromSpecStalk (genericPoint X) ≫ t = Spec.map (CommRingCat.ofHom (constants_2 t)) := by
  have h1 : t = t ≫ (Spec (.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  conv_lhs => rw [h1]
  rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc,
    ← Spec.map_comp, ← Spec.map_comp, constants_2, CommRingCat.ofHom_hom, Category.assoc]

def core_arithmetic_nonempty_lem {F : Type} [Field F] (C C' : SmoothCurve F) (e : C'.field →ₐ[F] C.field) :
    Spec C.X.functionField ⟶ C'.X :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

lemma artin_galois_prop_lem_1022 {F : Type} [Field F] (C C' : SmoothCurve F) (e : C'.field →ₐ[F] C.field) :
    core_arithmetic_nonempty_lem C C' e ≫ C'.hom = C.X.fromSpecStalk (genericPoint C.X) ≫ C.hom := by
  rw [core_arithmetic_nonempty_lem, Category.assoc, schemes_curves_eq_of_scheme_lem_1180, schemes_curves_eq_of_scheme_lem_1180]
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  ext a
  exact e.commutes a

lemma schemes_curves_prop_lem_16 (hL : ArtinGaloisNs418) {F : Type} [Field F] (C : SmoothCurve F) (x : C.X) :
    ValuationRing (C.X.presheaf.stalk x) := by
  obtain ⟨-, E, hE⟩ := hL F C
  rw [ValuationRing.iff_isInteger_or_isInteger (C.X.presheaf.stalk x) C.X.functionField]
  intro y
  have h : (E x).1.toSubring = localRing x := (hE x).1
  have key : ∀ z, z ∈ (E x).1 → IsLocalization.IsInteger (C.X.presheaf.stalk x) z := by
    intro z hz
    have hz' : z ∈ localRing x := h ▸ hz
    obtain ⟨w, hw⟩ := hz'
    exact ⟨w, hw⟩
  rcases (E x).1.mem_or_inv_mem y with h' | h'
  · exact Or.inl (key y h')
  · exact Or.inr (key _ h')

lemma schemes_curves_eq_of_scheme_lem_430 {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) {x : X}
    (hx : x ∈ U) (hη : genericPoint X ∈ U) :
    U.fromSpecStalkOfMem (genericPoint X) hη =
      Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫
        U.fromSpecStalkOfMem x hx := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

instance schemes_curves_prop_of_inj_lem_12 (X : Scheme.{0}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (s₁ := {genericPoint X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec X).def

def sumProdDef (hL : ArtinGaloisNs418) {F : Type} [Field F] (C C' : SmoothCurve F)
    (e : C'.field →ₐ[F] C.field) (x : C.X) : ValuativeCommSq C'.hom :=
  haveI hd : IsDomain (C.X.presheaf.stalk x) := inferInstance
  @ValuativeCommSq.mk _ _ C'.hom (C.X.presheaf.stalk x) _ hd (schemes_curves_prop_lem_16 hL C x)
    C.X.functionField _ _ _ (core_arithmetic_nonempty_lem C C' e) (C.X.fromSpecStalk x ≫ C.hom) ⟨by
      rw [artin_galois_prop_lem_1022]
      exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc
        ((genericPoint_spec C.X).specializes trivial) C.hom).symm⟩

lemma lift (hL : ArtinGaloisNs418) {F : Type} [Field F] (C C' : SmoothCurve F)
    (e : C'.field →ₐ[F] C.field) (x : C.X) :
    ∃ l : Spec (C.X.presheaf.stalk x) ⟶ C'.X,
      Spec.map (C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial)) ≫
        l = core_arithmetic_nonempty_lem C C' e ∧ l ≫ C'.hom = C.X.fromSpecStalk x ≫ C.hom := by
  have hU : UniversallyClosed C'.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hU
  obtain ⟨⟨l, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩⟩ := (hU.1 (sumProdDef hL C C' e x)).exists_lift
  exact ⟨l, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩

end ArtinGaloisNs2140

open CategoryTheory AlgebraicGeometry ArtinGaloisNs2140 in
theorem ArtinGaloisNs2140 : IsArtinGaloisEqPred1388 := by
  intro hL F _ C C' e
  have : C'.X.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from C'.hom]
    infer_instance⟩
  have hg := artin_galois_prop_lem_1022 C C' e
  let φ := Scheme.RationalMap.ofFunctionField C.hom C'.hom (core_arithmetic_nonempty_lem C C' e) hg
  have hφ : φ.fromFunctionField = core_arithmetic_nonempty_lem C C' e :=
    Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  have hdom : φ.domain = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨l, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := lift hL C C' e x
    let P := Scheme.PartialMap.ofFromSpecStalk C.hom C'.hom l polynomial_rings_mem_of_mvpoly_poly_lem_170
    have hx : x ∈ P.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    refine Scheme.RationalMap.mem_domain.mpr ⟨P, hx, ?_⟩
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    rw [hφ, Scheme.RationalMap.fromFunctionField_toRationalMap]
    have hl := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk C.hom C'.hom l polynomial_rings_mem_of_mvpoly_poly_lem_170
    dsimp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem] at hl ⊢
    rw [schemes_curves_eq_of_scheme_lem_430 _ hx, Category.assoc, hl]
    exact val_fld_1682
  let Q := φ.toPartialMap
  have hQ : Q.domain = ⊤ := hdom
  have : IsIso Q.domain.ι := by
    rw [← C.X.isoOfEq_hom_ι hQ]
    have : IsIso (⊤ : C.X.Opens).ι := show IsIso C.X.topIso.hom from inferInstance
    infer_instance
  have hgen : C.X.fromSpecStalk (genericPoint C.X) ≫ inv Q.domain.ι ≫ Q.hom =
      core_arithmetic_nonempty_lem C C' e := by
    have hη : genericPoint C.X ∈ Q.domain := hQ ▸ trivial
    rw [← Q.domain.fromSpecStalkOfMem_ι _ hη, Category.assoc, IsIso.hom_inv_id_assoc, ← hφ,
      ← φ.toRationalMap_toPartialMap, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  refine ⟨inv Q.domain.ι ≫ Q.hom, ?_, hgen⟩
  refine ext_of_isDominant (C.X.fromSpecStalk (genericPoint C.X)) ?_
  rw [← Category.assoc, hgen, hg]

end Arithmetic2.SmoothCurve
