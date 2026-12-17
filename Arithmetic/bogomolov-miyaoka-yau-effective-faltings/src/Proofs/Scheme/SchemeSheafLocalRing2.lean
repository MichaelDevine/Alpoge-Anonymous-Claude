import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6141

open CategoryTheory AlgebraicGeometry IsLocalRing

variable {F : Type} [Field F] (C : AuxNs2369 F)

def schemeRingHomDef_22 (x : C.X) : F →+* C.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial).hom

theorem aux_eq_lem_10160 (x : C.X) (c : F) :
    algebraMap F C.field c = algebraMap (C.X.presheaf.stalk x) C.field (schemeRingHomDef_22 C x c) := by
  have h := TopCat.Presheaf.germ_stalkSpecializes C.X.presheaf (U := ⊤) (y := x) trivial
    ((genericPoint_spec C.X).specializes trivial)
  exact (congrArg (fun g => g.hom (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c))) h).symm

theorem aux_sym_59 {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = aux_sym_5398 x)
    (a : C.X.presheaf.stalk x) :
    W.valuation (algebraMap _ C.field a) < 1 ↔ a ∈ maximalIdeal (C.X.presheaf.stalk x) := by
  have hmem : ∀ b : C.X.presheaf.stalk x, algebraMap _ C.field b ∈ W := by
    intro b
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨b, rfl⟩
  have hinj : Function.Injective (algebraMap (C.X.presheaf.stalk x) C.field) :=
    IsFractionRing.injective _ _
  rw [← W.valuation_lt_one_iff ⟨_, hmem a⟩, mem_maximalIdeal, mem_maximalIdeal,
    mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
  constructor
  · rintro ⟨U, hU⟩
    have aux_sym_6589 : ((↑U⁻¹ : W) : C.field) ∈ W.toSubring := (↑U⁻¹ : W).2
    rw [hW] at aux_sym_6589
    obtain ⟨b, hb⟩ := aux_sym_6589
    refine IsUnit.of_mul_eq_one b (hinj ?_)
    have h1 := congrArg Subtype.val U.mul_inv
    rw [hU] at h1
    rw [map_mul, map_one, hb]
    simpa using h1
  · rintro ⟨⟨u, v, huv, -⟩, rfl⟩
    refine IsUnit.of_mul_eq_one (a := (⟨_, hmem u⟩ : W)) ⟨_, hmem v⟩ (Subtype.ext ?_)
    simp [← map_mul, huv]

theorem aux_lem_584 {x : C.X} (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (hl : IsLocalHom τ.hom)
    (hτ : τ.hom.comp (schemeRingHomDef_22 C x) = RingHom.id F) (a : C.X.presheaf.stalk x) (c : F)
    (h : a - schemeRingHomDef_22 C x c ∈ maximalIdeal (C.X.presheaf.stalk x)) : τ a = c := by
  by_contra aux_sym_8036
  have := hl
  apply h
  apply isUnit_of_map_unit τ.hom
  have : τ.hom (schemeRingHomDef_22 C x c) = c := by rw [← RingHom.comp_apply, hτ]; rfl
  rw [map_sub, this]
  exact (sub_ne_zero.mpr aux_sym_8036).isUnit

theorem mem_of_ring_hom_lem_21 {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = aux_sym_5398 x)
    (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (hl : IsLocalHom τ.hom)
    (hτ : τ.hom.comp (schemeRingHomDef_22 C x) = RingHom.id F) : W ∈ aux_sym_7738 F C.field := by
  have := hl
  refine ⟨fun c => ?_, fun y hy => ?_⟩
  · rw [aux_eq_lem_10160 C x]
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨_, rfl⟩
  · have hy' : y ∈ W.toSubring := hy
    rw [hW] at hy'
    obtain ⟨a, rfl⟩ := hy'
    refine ⟨τ a, ?_⟩
    rw [aux_eq_lem_10160 C x, ← map_sub, aux_sym_59 C W hW, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h2 := hu.map τ.hom
    have : τ.hom (schemeRingHomDef_22 C x (τ a)) = τ a := by rw [← RingHom.comp_apply, hτ]; rfl
    rw [map_sub, this, sub_self] at h2
    exact not_isUnit_zero h2

theorem eq_of_ring_hom_lem_249 {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = aux_sym_5398 x)
    (hP : W ∈ aux_sym_7738 F C.field) (τ τ' : C.X.presheaf.stalk x ⟶ CommRingCat.of F)
    (hl : IsLocalHom τ.hom) (hl' : IsLocalHom τ'.hom) (hτ : τ.hom.comp (schemeRingHomDef_22 C x) = RingHom.id F)
    (hτ' : τ'.hom.comp (schemeRingHomDef_22 C x) = RingHom.id F) : τ = τ' := by
  ext a
  have hmem : algebraMap _ C.field a ∈ W := by
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := hP.2 _ hmem
  rw [aux_eq_lem_10160 C x, ← map_sub, aux_sym_59 C W hW] at hc
  rw [aux_lem_584 C τ hl hτ a c hc, aux_lem_584 C τ' hl' hτ' a c hc]

theorem aux_lem_10021 {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = aux_sym_5398 x)
    (hP : W ∈ aux_sym_7738 F C.field) : ∃ σ : C.X.presheaf.stalk x ⟶ CommRingCat.of F,
      IsLocalHom σ.hom ∧ σ.hom.comp (schemeRingHomDef_22 C x) = RingHom.id F := by
  let r : F →+* ResidueField (C.X.presheaf.stalk x) :=
    (residue (C.X.presheaf.stalk x)).comp (schemeRingHomDef_22 C x)
  have hsurj : Function.Surjective r := by
    intro z
    obtain ⟨a, rfl⟩ := residue_surjective z
    have hmem : algebraMap _ C.field a ∈ W := by
      change _ ∈ W.toSubring
      rw [hW]
      exact ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hP.2 _ hmem
    rw [aux_eq_lem_10160 C x, ← map_sub, aux_sym_59 C W hW] at hc
    refine ⟨c, ?_⟩
    change residue _ (schemeRingHomDef_22 C x c) = residue _ a
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← neg_sub]
    exact neg_mem hc
  let eqv := RingEquiv.ofBijective r ⟨r.injective, hsurj⟩
  refine ⟨CommRingCat.ofHom (eqv.symm.toRingHom.comp (residue (C.X.presheaf.stalk x))),
    ⟨fun a ha => ?_⟩, ?_⟩
  · by_contra hna
    have h0 : residue _ a = 0 := (residue_eq_zero_iff a).mpr hna
    have h1 : eqv.symm (residue (C.X.presheaf.stalk x) a) = 0 := by rw [h0, map_zero]
    exact ha.ne_zero h1
  · ext c
    change eqv.symm (r c) = c
    exact eqv.symm_apply_apply c

theorem scheme_eq_lem_16 (s : Spec (.of F) ⟶ C.X) (φ : CommRingCat.of F ⟶ CommRingCat.of F)
    (h : s ≫ C.hom = Spec.map φ) :
    (Scheme.stalkClosedPointTo s).hom.comp (schemeRingHomDef_22 C (s (closedPoint _))) = φ.hom := by
  have key : ∀ g : Spec (.of F) ⟶ Spec (.of F), g = Spec.map φ →
      (Spec (.of F)).presheaf.germ ⊤ (g (closedPoint _)) trivial ≫ Scheme.stalkClosedPointTo g =
        (Scheme.ΓSpecIso (.of F)).hom ≫ φ := by
    rintro _ rfl
    exact Scheme.germ_stalkClosedPointTo_Spec φ
  have h1 : (Spec (.of F)).presheaf.germ ⊤ (C.hom (s (closedPoint _))) trivial ≫
      C.hom.stalkMap (s (closedPoint _)) ≫ Scheme.stalkClosedPointTo s =
        (Scheme.ΓSpecIso (.of F)).hom ≫ φ := by
    have h0 := key _ h
    rw [Scheme.stalkClosedPointTo_comp] at h0
    exact h0
  erw [Scheme.Hom.germ_stalkMap_assoc] at h1
  have h2 := congrArg (fun f => ((Scheme.ΓSpecIso (.of F)).inv ≫ f).hom) h1
  simp only [Iso.inv_hom_id_assoc] at h2
  refine Eq.trans ?_ h2
  ext c
  rfl

theorem aux_sym_402 {x y : C.X} (hxy : x = y) (W : ValuationSubring C.field)
    (hW : W.toSubring = aux_sym_5398 x) (hP : W ∈ aux_sym_7738 F C.field)
    (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (τ' : C.X.presheaf.stalk y ⟶ CommRingCat.of F)
    (hl : IsLocalHom τ.hom) (hl' : IsLocalHom τ'.hom)
    (hτ : τ.hom.comp (schemeRingHomDef_22 C x) = RingHom.id F)
    (hτ' : τ'.hom.comp (schemeRingHomDef_22 C y) = RingHom.id F) :
    Spec.map τ ≫ C.X.fromSpecStalk x = Spec.map τ' ≫ C.X.fromSpecStalk y := by
  subst hxy
  have := hl
  have := hl'
  rw [eq_of_ring_hom_lem_249 C W hW hP τ τ' hl hl' hτ hτ']

end AuxNs6141

open AuxNs6141 CategoryTheory AlgebraicGeometry IsLocalRing in
theorem AuxNs6141 : auxDef_13418 := by
  intro hL F _ C
  obtain ⟨-, e, he⟩ := hL F C
  have : IsLocalRing (CommRingCat.of F) := inferInstanceAs (IsLocalRing F)
  have hloc : ∀ s : C.AuxStruct13, IsLocalHom (Scheme.stalkClosedPointTo s.1).hom :=
    fun s => Scheme.isLocalHom_stalkClosedPointTo' s.1
  have aux_sym_8526 : ∀ s : C.AuxStruct13, (Scheme.stalkClosedPointTo s.1).hom.comp (schemeRingHomDef_22 C s.aux_decl_415) =
      RingHom.id F := by
    intro s
    have := scheme_eq_lem_16 C s.1 (𝟙 _) (by rw [s.2, Spec.map_id])
    exact this
  let f : C.AuxStruct13 → aux_sym_7738 F C.field := fun s =>
    ⟨(e s.aux_decl_415).1,
      mem_of_ring_hom_lem_21 C _ (he s.aux_decl_415).1 (Scheme.stalkClosedPointTo s.1) (hloc s) (aux_sym_8526 s)⟩
  have hinj : Function.Injective f := by
    intro s s' h
    have h' : (e s.aux_decl_415).1 = (e s'.aux_decl_415).1 := by
      have h'' := congrArg Subtype.val h
      exact h''
    have hc : s.aux_decl_415 = s'.aux_decl_415 := e.injective (Subtype.ext h')
    apply Subtype.ext
    refine (Scheme.Spec_stalkClosedPointTo_fromSpecStalk s.1).symm.trans
      (Eq.trans ?_ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk s'.1))
    exact aux_sym_402 C hc _ (he s.aux_decl_415).1 (f s).2 _ _ (hloc s) (hloc s') (aux_sym_8526 s) (aux_sym_8526 s')
  have hsurj : Function.Surjective f := by
    rintro ⟨W, hP⟩
    set x := e.symm ⟨W, hP.1⟩ with h_step_5469
    have hx : (e x).1 = W := by simp [x]
    have hW : W.toSubring = aux_sym_5398 x := hx ▸ (he x).1
    obtain ⟨σ, hloc, hσ⟩ := aux_lem_10021 C W hW hP
    let s : Spec (.of F) ⟶ C.X := Spec.map σ ≫ C.X.fromSpecStalk x
    have aux_sym_2202 : s (closedPoint _) = x := by
      change C.X.fromSpecStalk x ((Spec.map σ) (closedPoint (CommRingCat.of F))) = x
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (s ≫ C.hom)
    have h1 := scheme_eq_lem_16 C s φ hφ.symm
    have h2 : (Scheme.stalkClosedPointTo s).hom.comp (schemeRingHomDef_22 C (s (closedPoint _))) =
        RingHom.id F := by
      have h3 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk σ ⊤ trivial
      have h4 := congrArg (fun g => ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ g).hom) h3
      rw [← hσ]
      refine Eq.trans ?_ (h4.trans ?_) <;> ext c <;> rfl
    have hφ1 : φ = 𝟙 _ := by
      ext c
      rw [← h1, h2]
      rfl
    refine ⟨⟨s, by rw [← hφ, hφ1, Spec.map_id]⟩, Subtype.ext ?_⟩
    change (e (s (closedPoint _))).1 = W
    rw [aux_sym_2202, hx]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun s => (he s.aux_decl_415).1⟩

end aux_sym_5167.AuxNs2369
