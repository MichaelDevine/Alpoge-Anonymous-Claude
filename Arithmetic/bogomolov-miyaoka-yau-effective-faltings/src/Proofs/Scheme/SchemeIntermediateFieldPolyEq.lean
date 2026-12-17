import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1128
open aux_sym_6463.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry AuxNs2369 Limits
open scoped Classical

theorem aux_eq_lem_10155 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spec g ≫ spec f = spec (g.comp f) := (Spec.map_comp _ _).symm

theorem aux_sym_4199 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (h : Function.Injective f) :
    IsDominant (spec f) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2
      (by rw [(RingHom.injective_iff_ker_eq_bot f).1 h]; exact bot_le)⟩

theorem aux_eq_lem_244 {A M : Type} [CommRing A] [Field M] (j : A →+* M) (h : Function.Injective j) {Z : Scheme.{0}}
    [Z.IsSeparated] {f g : Spec (.of A) ⟶ Z} (e : spec j ≫ f = spec j ≫ g) : f = g := by
  have := aux_sym_4199 j h
  have : IsDomain (CommRingCat.of A) := h.isDomain j
  exact ext_of_isDominant (spec j) e

theorem aux_lem_525 {X : Scheme.{0}} {A : CommRingCat.{0}} (t : X ⟶ Spec A) [IsSeparated t] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from t]; infer_instance⟩

theorem of_ring_hom_lem_143 {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) : IsIso (spec e.toRingHom) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  infer_instance

theorem aux_lem_29120 {A F : Type} [CommRing A] [Field F] (j : A →+* F) (h : Function.Injective j) (S : Subring F)
    (hS : Set.range j = S) : ∃ e : A ≃+* S, S.subtype.comp e.toRingHom = j := by
  have m : ∀ a, j a ∈ S := fun a => by rw [← SetLike.mem_coe, ← hS]; exact ⟨a, rfl⟩
  refine ⟨.ofBijective (j.codRestrict S m) ⟨fun a b e => h (congrArg Subtype.val e), fun s => ?_⟩, rfl⟩
  obtain ⟨a, e⟩ : s.1 ∈ Set.range j := hS ▸ s.2
  exact ⟨a, Subtype.ext e⟩

variable {M ι : Type} [Field M] {A : ι → Subring M}

structure AuxNs2555 (Y : Scheme.{0}) (w : ∀ b, Spec (.of (A b)) ⟶ Y) : Prop where
  isOpen : ∀ b, IsOpenImmersion (w b)
  cover : ∀ y, ∃ b q, w b q = y
  agree : ∀ b b', spec (A b).subtype ≫ w b = spec (A b').subtype ≫ w b'

theorem AuxNs2555.aux_sym_229 {Y Z : Scheme.{0}} [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : AuxNs2555 Y w)
    (g : ∀ b, Spec (.of (A b)) ⟶ Z) (e : ∀ b b', spec (A b).subtype ≫ g b = spec (A b').subtype ≫ g b') :
    ∃ f : Y ⟶ Z, ∀ b, w b ≫ f = g b := by
  have := h.isOpen
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen
  have H : ∀ b b', pullback.fst (w b) (w b') ≫ g b = pullback.snd _ _ ≫ g b' := fun b b' => by
    let l : Spec (.of M) ⟶ pullback (w b) (w b') := pullback.lift _ _ (h.agree b b')
    have : IsDominant (l ≫ pullback.fst (w b) (w b')) := by
      rw [pullback.lift_fst]; exact aux_sym_4199 _ Subtype.val_injective
    have := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst (w b) (w b'))
    have := isReduced_of_isOpenImmersion (pullback.fst (w b) (w b'))
    refine ext_of_isDominant l ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, e b b']
  exact ⟨𝒰.glueMorphisms g H, fun b => 𝒰.ι_glueMorphisms g H b⟩

theorem AuxNs2555.ext {Y Z : Scheme.{0}} {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : AuxNs2555 Y w) {f g : Y ⟶ Z}
    (e : ∀ b, w b ≫ f = w b ≫ g) : f = g :=
  Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen : Y.OpenCover) f g e

theorem AuxNs2555.aux_sym_369 {Y Z : Scheme.{0}} [Y.IsSeparated] [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y}
    {w' : ∀ b, Spec (.of (A b)) ⟶ Z} (h : AuxNs2555 Y w) (h' : AuxNs2555 Z w') : ∃ e : Y ≅ Z, ∀ b, w b ≫ e.hom = w' b := by
  obtain ⟨f, hf⟩ := h.aux_sym_229 w' h'.agree
  obtain ⟨g, hg⟩ := h'.aux_sym_229 w h.agree
  exact ⟨⟨f, g, h.ext fun b => by rw [reassoc_of% hf, hg, Category.comp_id],
    h'.ext fun b => by rw [reassoc_of% hg, hf, Category.comp_id]⟩, hf⟩

theorem aux_sym_6354 {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (s : Set M) :
    gen (⊤ : Subring E) s = (Algebra.adjoin R s).toSubring := by
  rw [Algebra.adjoin_eq_ring_closure, h, gen, Subring.coe_top, Set.image_univ]

theorem subring_iff_of_alg_hom_lem {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (x y : M) :
    y ∈ aux_sym_2147 (⊤ : Subring E) x ↔ y ∈ aux_sym_354 R x := by
  rw [iff_of_subring_lem_4, aux_sym_6354 h]; rfl

theorem scheme_subring_eq_lem {E : Type} [Field E] [CharZero E] (C : AuxNs2369 E) (x : C.field) (hx : Transcendental E x) :
    ∃ w : ∀ b : Bool, Spec (.of (aux_sym_2147 (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X, AuxNs2555 C.X w ∧
      ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w b := by
  obtain ⟨G⟩ := aux_lem_2201.aux_sym_1572 (⊤ : ValuationSubring E) C.field x hx.ne_zero
  obtain ⟨i, hi, ha⟩ := AuxNs4826 aux_lem_2201.toAuxStruct230 E C ⊤ x G hx
  have hb := ha.trans (AuxNs4537.aux_eq_lem_4186 G)
  have : IsIso (spec (⊤ : ValuationSubring E).subtype) := of_ring_hom_lem_143 (.ofBijective (⊤ : ValuationSubring E).subtype
    ⟨Subtype.val_injective, fun a => ⟨⟨a, trivial⟩, rfl⟩⟩)
  have : IsIso i := hi.isIso_fst_of_isIso
  have hr : Set.range (algebraMap (⊤ : ValuationSubring E) C.field) = Set.range (algebraMap E C.field) :=
    Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨⟨a, trivial⟩, e⟩⟩
  have key : ∀ (φ : C.field) (a : Spec (.of (aux_sym_354 (⊤ : ValuationSubring E) φ)) ⟶ G.X), IsOpenImmersion a →
      C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (aux_sym_354 _ φ).val.toRingHom ≫ a →
      ∃ w : Spec (.of (aux_sym_2147 (⊤ : Subring E) φ)) ⟶ C.X, IsOpenImmersion w ∧ (∀ y, i y ∈ Set.range a → ∃ q, w q = y) ∧
        C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w := fun φ a _ h => by
    obtain ⟨e, he⟩ := aux_lem_29120 (aux_sym_354 (⊤ : ValuationSubring E) φ).val.toRingHom Subtype.val_injective
      (aux_sym_2147 (⊤ : Subring E) φ) (Set.ext fun y => ⟨fun ⟨z, e⟩ => (subring_iff_of_alg_hom_lem hr φ y).2 (e ▸ z.2),
        fun m => ⟨⟨y, (subring_iff_of_alg_hom_lem hr φ y).1 m⟩, rfl⟩⟩)
    have := of_ring_hom_lem_143 e
    refine ⟨spec e.toRingHom ≫ a ≫ inv i, inferInstance, fun y ⟨q, hq⟩ => ?_, ?_⟩
    · obtain ⟨q', rfl⟩ := (spec e.toRingHom).surjective q
      refine ⟨q', i.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hq]; rfl
    · rw [← Category.assoc, aux_eq_lem_10155, he, ← reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨w, o, c, g⟩ := key x G.a G.scheme_fld_17 ha
  obtain ⟨w', o', c', g'⟩ := key x⁻¹ G.b G.scheme_fld_15 hb
  let v : ∀ b : Bool, Spec (.of (aux_sym_2147 (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X := fun b => Bool.rec w w' b
  have hg : ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ v b := fun b => Bool.rec g g' b
  refine ⟨v, ⟨fun b => Bool.rec o o' b, fun y => ?_, fun b b' => (hg b).symm.trans (hg b')⟩, hg⟩
  rcases (G.cover ▸ Set.mem_univ (i y) : i y ∈ Set.range G.a ∪ Set.range G.b) with h | h
  · exact ⟨false, c y h⟩
  · exact ⟨true, c' y h⟩

theorem aux_iff_lem_1376 {F : Type} [Field F] (V : AuxNs4790 F) (y : V.X) (g : V.X.functionField) :
    subringDef_37 (V.AuxStruct4 y) (V.ι g) ↔ AuxNs5534 y g := by
  have m : ∀ g, V.ι g ∈ V.AuxStruct4 y ↔ g ∈ aux_sym_5398 y := fun g =>
    ⟨fun ⟨g', h, e⟩ => V.ι.injective e ▸ h, fun h => ⟨g, h, rfl⟩⟩
  rw [subringDef_37, AuxNs5534, ← map_inv₀, m, m, _root_.map_ne_zero]

theorem scheme_iff_of_subring_lem {F : Type} [Field F] (V : AuxNs4790 F) {U : V.X.Opens} {B : Subring F} (h : V.AuxStruct170 U B) :
    ∃ u : Spec (.of B) ⟶ V.X, IsOpenImmersion u ∧ Set.range u = U ∧
      spec B.subtype ≫ u = spec V.ι ≫ V.X.fromSpecStalk (genericPoint V.X) ∧
        ∀ (q : PrimeSpectrum B) (a : B), subringDef_37 (V.AuxStruct4 (u q)) a.1 ↔ a ∉ q.asIdeal := by
  obtain ⟨hU, hg, hB, -⟩ := h
  obtain ⟨e, he⟩ := aux_lem_29120 (V.ι.comp (V.X.presheaf.germ U _ hg).hom)
    (V.ι.injective.comp (germ_injective_of_isIntegral V.X _ hg)) B (by
      rw [← hB]; exact Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨_, ⟨hg, a, rfl⟩, e⟩, fun ⟨_, ⟨_, a, rfl⟩, e⟩ => ⟨a, e⟩⟩)
  have := of_ring_hom_lem_143 e
  have hr : Set.range (spec e.toRingHom ≫ hU.fromSpec) = U := by
    rw [← hU.range_fromSpec, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (spec e.toRingHom).surjective.range_comp _
  refine ⟨spec e.toRingHom ≫ hU.fromSpec, inferInstance, hr, ?_, fun q a => ?_⟩
  · rw [← Category.assoc, aux_eq_lem_10155, he, ← hU.fromSpecStalk_eq_fromSpecStalk hg, IsAffineOpen.fromSpecStalk,
      ← aux_eq_lem_10155, Category.assoc]; rfl
  · obtain ⟨s, rfl⟩ := e.surjective a
    have e1 : (e s).1 = V.ι (V.X.presheaf.germ U _ hg s) := RingHom.congr_fun he s
    rw [e1, aux_iff_lem_1376, (((aux_sym_126.aux_sym_6007 AuxNs409.aux_sym_7389 aux_lem_2201).fld_1671 V.X).2.2 U hg s _
      (by rw [← SetLike.mem_coe, ← hr]; exact ⟨q, rfl⟩)).2]
    change spec e.toRingHom q ∈ hU.fromSpec ⁻¹ᵁ V.X.basicOpen s ↔ _
    rw [hU.fromSpec_preimage_basicOpen]; rfl

end aux_sym_5167.AuxNs99.AuxNs1128
