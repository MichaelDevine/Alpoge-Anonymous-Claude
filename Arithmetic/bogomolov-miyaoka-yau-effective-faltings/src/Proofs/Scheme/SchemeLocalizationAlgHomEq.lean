import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4629

open CategoryTheory AlgebraicGeometry

lemma scheme_eq_lem_98 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    X.fromSpecStalk (genericPoint X) ≫ t = Spec.map (CommRingCat.ofHom (aux_sym_391 t)) := by
  have h1 : t = t ≫ (Spec (.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  conv_lhs => rw [h1]
  rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc,
    ← Spec.map_comp, ← Spec.map_comp, aux_sym_391, CommRingCat.ofHom_hom, Category.assoc]

def aux_sym_296 {F : Type} [Field F] (C C' : AuxNs2369 F) (e : C'.field →ₐ[F] C.field) :
    Spec C.X.functionField ⟶ C'.X :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

lemma aux_lem_10339 {F : Type} [Field F] (C C' : AuxNs2369 F) (e : C'.field →ₐ[F] C.field) :
    aux_sym_296 C C' e ≫ C'.hom = C.X.fromSpecStalk (genericPoint C.X) ≫ C.hom := by
  rw [aux_sym_296, Category.assoc, scheme_eq_lem_98, scheme_eq_lem_98]
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  ext a
  exact e.commutes a

lemma aux_lem_514 (hL : AuxNs1134) {F : Type} [Field F] (C : AuxNs2369 F) (x : C.X) :
    ValuationRing (C.X.presheaf.stalk x) := by
  obtain ⟨-, E, hE⟩ := hL F C
  rw [ValuationRing.iff_isInteger_or_isInteger (C.X.presheaf.stalk x) C.X.functionField]
  intro y
  have h : (E x).1.toSubring = aux_sym_5398 x := (hE x).1
  have key : ∀ z, z ∈ (E x).1 → IsLocalization.IsInteger (C.X.presheaf.stalk x) z := by
    intro z hz
    have hz' : z ∈ aux_sym_5398 x := h ▸ hz
    obtain ⟨w, hw⟩ := hz'
    exact ⟨w, hw⟩
  rcases (E x).1.mem_or_inv_mem y with h' | h'
  · exact Or.inl (key y h')
  · exact Or.inr (key _ h')

lemma scheme_lem_48 {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) {x : X}
    (hx : x ∈ U) (hη : genericPoint X ∈ U) :
    U.fromSpecStalkOfMem (genericPoint X) hη =
      Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫
        U.fromSpecStalkOfMem x hx := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

instance aux_sym_4199 (X : Scheme.{0}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (s₁ := {genericPoint X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec X).def

def aux_decl_437 (hL : AuxNs1134) {F : Type} [Field F] (C C' : AuxNs2369 F)
    (e : C'.field →ₐ[F] C.field) (x : C.X) : ValuativeCommSq C'.hom :=
  haveI hd : IsDomain (C.X.presheaf.stalk x) := inferInstance
  @ValuativeCommSq.mk _ _ C'.hom (C.X.presheaf.stalk x) _ hd (aux_lem_514 hL C x)
    C.X.functionField _ _ _ (aux_sym_296 C C' e) (C.X.fromSpecStalk x ≫ C.hom) ⟨by
      rw [aux_lem_10339]
      exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc
        ((genericPoint_spec C.X).specializes trivial) C.hom).symm⟩

lemma lift (hL : AuxNs1134) {F : Type} [Field F] (C C' : AuxNs2369 F)
    (e : C'.field →ₐ[F] C.field) (x : C.X) :
    ∃ l : Spec (C.X.presheaf.stalk x) ⟶ C'.X,
      Spec.map (C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial)) ≫
        l = aux_sym_296 C C' e ∧ l ≫ C'.hom = C.X.fromSpecStalk x ≫ C.hom := by
  have hU : UniversallyClosed C'.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hU
  obtain ⟨⟨l, aux_sym_2961, aux_sym_7560⟩⟩ := (hU.1 (aux_decl_437 hL C C' e x)).exists_lift
  exact ⟨l, aux_sym_2961, aux_sym_7560⟩

end AuxNs4629

open CategoryTheory AlgebraicGeometry AuxNs4629 in
theorem AuxNs4629 : auxDef_9046 := by
  intro hL F _ C C' e
  have : C'.X.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from C'.hom]
    infer_instance⟩
  have hg := aux_lem_10339 C C' e
  let φ := Scheme.RationalMap.ofFunctionField C.hom C'.hom (aux_sym_296 C C' e) hg
  have hφ : φ.fromFunctionField = aux_sym_296 C C' e :=
    Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  have hdom : φ.domain = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨l, aux_sym_2961, aux_sym_7560⟩ := lift hL C C' e x
    let P := Scheme.PartialMap.ofFromSpecStalk C.hom C'.hom l aux_sym_7560
    have hx : x ∈ P.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    refine Scheme.RationalMap.mem_domain.mpr ⟨P, hx, ?_⟩
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    rw [hφ, Scheme.RationalMap.fromFunctionField_toRationalMap]
    have hl := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk C.hom C'.hom l aux_sym_7560
    dsimp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem] at hl ⊢
    rw [scheme_lem_48 _ hx, Category.assoc, hl]
    exact aux_sym_2961
  let Q := φ.toPartialMap
  have hQ : Q.domain = ⊤ := hdom
  have : IsIso Q.domain.ι := by
    rw [← C.X.isoOfEq_hom_ι hQ]
    have : IsIso (⊤ : C.X.Opens).ι := show IsIso C.X.topIso.hom from inferInstance
    infer_instance
  have hgen : C.X.fromSpecStalk (genericPoint C.X) ≫ inv Q.domain.ι ≫ Q.hom =
      aux_sym_296 C C' e := by
    have hη : genericPoint C.X ∈ Q.domain := hQ ▸ trivial
    rw [← Q.domain.fromSpecStalkOfMem_ι _ hη, Category.assoc, IsIso.hom_inv_id_assoc, ← hφ,
      ← φ.toRationalMap_toPartialMap, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  refine ⟨inv Q.domain.ι ≫ Q.hom, ?_, hgen⟩
  refine ext_of_isDominant (C.X.fromSpecStalk (genericPoint C.X)) ?_
  rw [← Category.assoc, hgen, hg]

end aux_sym_5167.AuxNs2369
