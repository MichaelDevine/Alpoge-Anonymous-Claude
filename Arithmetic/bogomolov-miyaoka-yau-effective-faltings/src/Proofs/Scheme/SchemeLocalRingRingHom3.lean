import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6202
open CategoryTheory AlgebraicGeometry AuxNs2369

variable {F : Type} [Field F] (M : AuxNs4790 F)

def aux_sym_240 : M.X.presheaf.stalk (genericPoint M.X) ⟶ .of F := CommRingCat.ofHom M.ι

def aux_sym_283 : Spec (.of F) ⟶ M.X :=
  Spec.map (aux_sym_240 M) ≫ M.X.fromSpecStalk (genericPoint M.X)

def aux_decl_367 (y : M.X) : M.X.presheaf.stalk y ⟶ .of F :=
  M.X.presheaf.stalkSpecializes ((genericPoint_spec M.X).specializes trivial) ≫
    aux_sym_240 M

theorem aux_lem_3732 (y : M.X) (a : M.X.presheaf.stalk y) : aux_decl_367 M y a = M.ι (algebraMap _ _ a) := rfl

theorem scheme_eq_lem_62 (y : M.X) : Spec.map (aux_decl_367 M y) ≫ M.X.fromSpecStalk y = aux_sym_283 M := by
  rw [aux_decl_367, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, aux_sym_283]

theorem aux_lem_8092 {y : M.X} {x : F} : x ∈ M.AuxStruct4 y ↔ ∃ a, aux_decl_367 M y a = x := by
  simp [AuxNs4790.AuxStruct4, aux_sym_5398, ← aux_lem_3732]

theorem aux_injective_lem_337 (y : M.X) : Function.Injective (aux_decl_367 M y) :=
  M.ι.injective.comp (IsFractionRing.injective (M.X.presheaf.stalk y) M.X.functionField)

def ev {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Γ(M.X, U) ⟶ .of F :=
  M.X.presheaf.germ U _ h ≫ aux_sym_240 M

theorem aux_eq_lem_13378 {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) :
    Spec.map (ev M h) ≫ hU.fromSpec = aux_sym_283 M := by
  rw [ev, Spec.map_comp, Category.assoc, aux_sym_283, ← hU.fromSpecStalk_eq_fromSpecStalk h]
  rfl

theorem aux_lem_9575 {U : M.X.Opens} (h : genericPoint M.X ∈ U) : M.ι '' aux_decl_58 U = (ev M h).hom.range := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨h, a, rfl⟩, rfl⟩

theorem aux_injective_lem_320 {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Function.Injective (ev M h) :=
  M.ι.injective.comp (germ_injective_of_isIntegral M.X _ h)

theorem aux_eq_lem_1627 (p : Spec (.of F)) : aux_sym_283 M p = genericPoint M.X := by
  rw [aux_sym_283, Scheme.Hom.comp_apply]
  convert Scheme.fromSpecStalk_closedPoint (X := M.X) (x := genericPoint M.X)
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum M.X.functionField) _ _)

instance : IsDominant (aux_sym_283 M) := by
  refine ⟨Dense.mono (s₁ := {genericPoint M.X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨IsLocalRing.closedPoint F, aux_eq_lem_1627 M _⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec M.X).def

instance : M.X.IsSeparated := ⟨by
  rw [← Limits.terminal.comp_from M.b]
  infer_instance⟩

theorem scheme_alg_hom_iff_of_ring_hom_lem {F' : Type} [Field F'] (i : F →+* F') (M' : AuxNs4790 F') (π : M'.X ⟶ M.X) (y : M'.X) :
    (∀ a : M.X.presheaf.stalk (π y), M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))) ↔
      aux_sym_283 M' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ aux_sym_283 M := by
  rw [← scheme_eq_lem_62 M' y, ← scheme_eq_lem_62 M (π y), Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h
    ext a
    exact h a
  · intro h a
    exact congrArg (fun f => f.hom a) h

def AuxNs188 (W : ValuationSubring F) (y : M.X) : Prop := AuxNs4911 W (M.AuxStruct4 y : Set F)

theorem aux_lem_25855 (y : M.X) : ∃ W, AuxNs188 M W y := by
  let A : LocalSubring F := .range (aux_decl_367 M y).hom
  obtain ⟨W, hW⟩ := A.exists_le_valuationSubring
  obtain ⟨h, hl⟩ := LocalSubring.le_def.1 hW
  have e : ∀ x, x ∈ M.AuxStruct4 y ↔ x ∈ A.toSubring := fun x => by
    rw [aux_lem_8092]; rfl
  refine ⟨W, fun x hx => h ((e x).1 hx), fun f hf h1 => ?_⟩
  have hu : IsUnit (Subring.inclusion h ⟨f, (e f).1 hf⟩) := (W.valuation_eq_one_iff ⟨f, h ((e f).1 hf)⟩).2 h1
  obtain ⟨u, hu⟩ := (hl.1 _ hu).exists_right_inv
  have : f * u = 1 := congrArg Subtype.val hu
  rw [← eq_inv_of_mul_eq_one_right this]
  exact (e _).2 u.2

theorem eq_of_ring_hom_lem_336 {K : Type} [Field K] (W : ValuationSubring F) (i : K →+* F) {f : K}
    (h : (W.comap i).valuation f = 1) : W.valuation (i f) = 1 := by
  have aux_sym_1305 : f ≠ 0 := fun e => by simp [e] at h
  have h1 : f ∈ W.comap i := ((W.comap i).valuation_le_one_iff f).1 h.le
  have h2 : f⁻¹ ∈ W.comap i := ((W.comap i).valuation_le_one_iff _).1 (by simp [h])
  have h3 := (W.valuation_le_one_iff _).2 h1
  have h4 := (W.valuation_le_one_iff (i f⁻¹)).2 h2
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using aux_sym_1305)] at h4
  exact le_antisymm h3 h4

theorem aux_mem_lem_281 {W : ValuationSubring F} {y : M.X} (h : AuxNs188 M W y) {U : M.X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint M.X ∈ U) (hA : M.ι '' aux_decl_58 U ⊆ W) : y ∈ U := by
  have d : AuxNs4911 (W.comap M.ι) (aux_sym_5398 y) := by
    refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf h1 => ?_⟩
    obtain ⟨g, hg, e⟩ := h.2 _ ⟨f, hf, rfl⟩ (eq_of_ring_hom_lem_336 W _ h1)
    rwa [M.ι.injective (e.trans (map_inv₀ _ _).symm)] at hg
  obtain ⟨h1, -, h2⟩ := AuxNs5522 ℚ M.X M.b U hη
  have hs : aux_decl_58 U ⊆ W.comap M.ι := fun x hx => hA ⟨x, hx, rfl⟩
  obtain ⟨x, hx, aux_sym_3501⟩ := (h2 hU).2 _ hs
  exact ((AuxNs5514 ℚ M.X M.b (W.comap M.ι) fun a => hs (h1 a)).unique aux_sym_3501 d) ▸ hx

theorem AuxNs188.aux_sym_208 {M : AuxNs4790 F} {W : ValuationSubring F} {y : M.X} (h : AuxNs188 M W y) {U : M.X.Opens} {A : Subring F}
    (hU : M.AuxStruct170 U A) (hA : A ≤ W.toSubring) : y ∈ U := aux_mem_lem_281 M h hU.1 hU.2.1 (hU.2.2.1 ▸ hA)

theorem aux_sym_4741 {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) : M.AuxStruct170 U (ev M h).hom.range := by
  refine ⟨hU, h, aux_lem_9575 M h, fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩⟩
  · have hx' : x ∈ M.ι '' aux_decl_58 U := by rw [aux_lem_9575 M h]; exact hx
    obtain ⟨g, hg, rfl⟩ := hx'
    exact ⟨g, ((AuxNs5522 ℚ M.X M.b U h).2.1 g).1 hg y hy, rfl⟩
  · obtain ⟨W, hW⟩ := aux_lem_25855 M y
    refine aux_mem_lem_281 M hW hU h ?_
    rw [aux_lem_9575 M h]
    exact fun x hx => hW.1 (hy hx)

theorem aux_lem_11617 {X : Scheme.{0}} {B : CommRingCat.{0}} (a : Spec B ⟶ X) [IsOpenImmersion a] :
    ∃ e : Γ(X, a.opensRange) ⟶ B, Function.Bijective e ∧ Spec.map e ≫ (isAffineOpen_opensRange a).fromSpec = a := by
  let j := IsOpenImmersion.isoOfRangeEq a (isAffineOpen_opensRange a).fromSpec
    (by rw [IsAffineOpen.range_fromSpec]; rfl)
  obtain ⟨e, he⟩ := Spec.map_surjective j.hom
  have : IsIso (Spec.map e) := he ▸ inferInstance
  refine ⟨e, ?_, by rw [he]; exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  have : IsIso e := isIso_SpecMap_iff.1 this |> fun h => (ConcreteCategory.isIso_iff_bijective e).2 h
  exact ConcreteCategory.bijective_of_isIso e

theorem of_scheme_lem_242 {P : Scheme.{0}} (c : M.X ⟶ P) [IsClosedImmersion c] {B : CommRingCat.{0}} (a : Spec B ⟶ P)
    [IsOpenImmersion a] (φ : B ⟶ .of F) (h : Spec.map φ ≫ a = aux_sym_283 M ≫ c) :
    M.AuxStruct170 (c ⁻¹ᵁ a.opensRange) φ.hom.range := by
  have hV := isAffineOpen_opensRange a
  have hU : IsAffineOpen (c ⁻¹ᵁ a.opensRange) := hV.preimage c
  have hη : genericPoint M.X ∈ c ⁻¹ᵁ a.opensRange := by
    obtain ⟨p⟩ : Nonempty (Spec (.of F)) := inferInstance
    refine ⟨Spec.map φ p, ?_⟩
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, aux_eq_lem_1627]
  obtain ⟨e, he, ha⟩ := aux_lem_11617 a
  have key : c.app a.opensRange ≫ ev M hη = e ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ha, h,
      c.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec c hV hU, ← Category.assoc, aux_eq_lem_13378]
  convert aux_sym_4741 M hU hη using 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := he.2 b
    exact ⟨_, congrArg (fun f => f.hom b) key⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := c.app_surjective _ hV b
    exact ⟨_, congrArg (fun f => f.hom b) key.symm⟩

theorem scheme_eq_of_subring_lem {U : M.X.Opens} {A : Subring F} (h : M.AuxStruct170 U A) : ∃ χ : Spec (.of A) ⟶ M.X,
    IsOpenImmersion χ ∧ Set.range χ = U ∧ Spec.map (CommRingCat.ofHom A.subtype) ≫ χ = aux_sym_283 M := by
  obtain ⟨hU, hη, hA, -⟩ := h
  rw [aux_lem_9575 M hη] at hA
  have hA := SetLike.coe_injective hA
  subst hA
  let e : Γ(M.X, U) ≅ .of (ev M hη).hom.range := (RingEquiv.ofBijective (ev M hη).hom.rangeRestrict
    ⟨fun a b h => aux_injective_lem_320 M hη (congrArg Subtype.val h), (ev M hη).hom.rangeRestrict_surjective⟩).toCommRingCatIso
  refine ⟨Spec.map e.hom ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, (Spec.map e.hom).surjective.range_comp, hU.range_fromSpec]
  · rw [← Category.assoc, ← Spec.map_comp, ← aux_eq_lem_13378 M hU hη]
    rfl

end aux_sym_5167.AuxNs99.AuxNs6202
