import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs876

open CategoryTheory AlgebraicGeometry IsLocalRing

variable {F : Type} [Field F] (C : SmoothCurve F)

def schemeDef_182 (x : C.X) : F →+* C.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial).hom

theorem val_eq_lem_290 (x : C.X) (c : F) :
    algebraMap F C.field c = algebraMap (C.X.presheaf.stalk x) C.field (schemeDef_182 C x c) := by
  have h := TopCat.Presheaf.germ_stalkSpecializes C.X.presheaf (U := ⊤) (y := x) trivial
    ((genericPoint_spec C.X).specializes trivial)
  exact (congrArg (fun g => g.hom (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c))) h).symm

theorem mvpoly_poly_val_iff_lem {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing x)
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
    have core_arithmetic_eq_lem_15176 : ((↑U⁻¹ : W) : C.field) ∈ W.toSubring := (↑U⁻¹ : W).2
    rw [hW] at core_arithmetic_eq_lem_15176
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176
    refine IsUnit.of_mul_eq_one b (hinj ?_)
    have h1 := congrArg Subtype.val U.mul_inv
    rw [hU] at h1
    rw [map_mul, map_one, hb]
    simpa using h1
  · rintro ⟨⟨u, v, huv, -⟩, rfl⟩
    refine IsUnit.of_mul_eq_one (a := (⟨_, hmem u⟩ : W)) ⟨_, hmem v⟩ (Subtype.ext ?_)
    simp [← map_mul, huv]

theorem prime_eq_lem_4 {x : C.X} (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (hl : IsLocalHom τ.hom)
    (hτ : τ.hom.comp (schemeDef_182 C x) = RingHom.id F) (a : C.X.presheaf.stalk x) (c : F)
    (h : a - schemeDef_182 C x c ∈ maximalIdeal (C.X.presheaf.stalk x)) : τ a = c := by
  by_contra coeff_ne_zero_of_val_lem
  have := hl
  apply h
  apply isUnit_of_map_unit τ.hom
  have : τ.hom (schemeDef_182 C x c) = c := by rw [← RingHom.comp_apply, hτ]; rfl
  rw [map_sub, this]
  exact (sub_ne_zero.mpr coeff_ne_zero_of_val_lem).isUnit

theorem schemes_curves_mem_lem_278 {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing x)
    (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (hl : IsLocalHom τ.hom)
    (hτ : τ.hom.comp (schemeDef_182 C x) = RingHom.id F) : W ∈ card_le_lem_860 F C.field := by
  have := hl
  refine ⟨fun c => ?_, fun y hy => ?_⟩
  · rw [val_eq_lem_290 C x]
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨_, rfl⟩
  · have hy' : y ∈ W.toSubring := hy
    rw [hW] at hy'
    obtain ⟨a, rfl⟩ := hy'
    refine ⟨τ a, ?_⟩
    rw [val_eq_lem_290 C x, ← map_sub, mvpoly_poly_val_iff_lem C W hW, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h2 := hu.map τ.hom
    have : τ.hom (schemeDef_182 C x (τ a)) = τ a := by rw [← RingHom.comp_apply, hτ]; rfl
    rw [map_sub, this, sub_self] at h2
    exact not_isUnit_zero h2

theorem schemes_curves_eq_lem_2238 {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing x)
    (hP : W ∈ card_le_lem_860 F C.field) (τ τ' : C.X.presheaf.stalk x ⟶ CommRingCat.of F)
    (hl : IsLocalHom τ.hom) (hl' : IsLocalHom τ'.hom) (hτ : τ.hom.comp (schemeDef_182 C x) = RingHom.id F)
    (hτ' : τ'.hom.comp (schemeDef_182 C x) = RingHom.id F) : τ = τ' := by
  ext a
  have hmem : algebraMap _ C.field a ∈ W := by
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := hP.2 _ hmem
  rw [val_eq_lem_290 C x, ← map_sub, mvpoly_poly_val_iff_lem C W hW] at hc
  rw [prime_eq_lem_4 C τ hl hτ a c hc, prime_eq_lem_4 C τ' hl' hτ' a c hc]

theorem schemes_curves_eq_lem_1230 {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing x)
    (hP : W ∈ card_le_lem_860 F C.field) : ∃ σ : C.X.presheaf.stalk x ⟶ CommRingCat.of F,
      IsLocalHom σ.hom ∧ σ.hom.comp (schemeDef_182 C x) = RingHom.id F := by
  let r : F →+* ResidueField (C.X.presheaf.stalk x) :=
    (residue (C.X.presheaf.stalk x)).comp (schemeDef_182 C x)
  have hsurj : Function.Surjective r := by
    intro z
    obtain ⟨a, rfl⟩ := residue_surjective z
    have hmem : algebraMap _ C.field a ∈ W := by
      change _ ∈ W.toSubring
      rw [hW]
      exact ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hP.2 _ hmem
    rw [val_eq_lem_290 C x, ← map_sub, mvpoly_poly_val_iff_lem C W hW] at hc
    refine ⟨c, ?_⟩
    change residue _ (schemeDef_182 C x c) = residue _ a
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

theorem scheme_eq_lem_84 (s : Spec (.of F) ⟶ C.X) (φ : CommRingCat.of F ⟶ CommRingCat.of F)
    (h : s ≫ C.hom = Spec.map φ) :
    (Scheme.stalkClosedPointTo s).hom.comp (schemeDef_182 C (s (closedPoint _))) = φ.hom := by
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

theorem schemes_curves_eq_lem_44 {x y : C.X} (hxy : x = y) (W : ValuationSubring C.field)
    (hW : W.toSubring = localRing x) (hP : W ∈ card_le_lem_860 F C.field)
    (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (τ' : C.X.presheaf.stalk y ⟶ CommRingCat.of F)
    (hl : IsLocalHom τ.hom) (hl' : IsLocalHom τ'.hom)
    (hτ : τ.hom.comp (schemeDef_182 C x) = RingHom.id F)
    (hτ' : τ'.hom.comp (schemeDef_182 C y) = RingHom.id F) :
    Spec.map τ ≫ C.X.fromSpecStalk x = Spec.map τ' ≫ C.X.fromSpecStalk y := by
  subst hxy
  have := hl
  have := hl'
  rw [schemes_curves_eq_lem_2238 C W hW hP τ τ' hl hl' hτ hτ']

end SchemesCurvesNs876

open SchemesCurvesNs876 CategoryTheory AlgebraicGeometry IsLocalRing in
theorem SchemesCurvesNs876 : IsArtinGaloisEqPred2130 := by
  intro hL F _ C
  obtain ⟨-, e, he⟩ := hL F C
  have : IsLocalRing (CommRingCat.of F) := inferInstanceAs (IsLocalRing F)
  have hloc : ∀ s : C.CoreArithmeticNs62, IsLocalHom (Scheme.stalkClosedPointTo s.1).hom :=
    fun s => Scheme.isLocalHom_stalkClosedPointTo' s.1
  have coreArithmeticDef_2274 : ∀ s : C.CoreArithmeticNs62, (Scheme.stalkClosedPointTo s.1).hom.comp (schemeDef_182 C s.polynomial_rings_prop_lem_22) =
      RingHom.id F := by
    intro s
    have := scheme_eq_lem_84 C s.1 (𝟙 _) (by rw [s.2, Spec.map_id])
    exact this
  let f : C.CoreArithmeticNs62 → card_le_lem_860 F C.field := fun s =>
    ⟨(e s.polynomial_rings_prop_lem_22).1,
      schemes_curves_mem_lem_278 C _ (he s.polynomial_rings_prop_lem_22).1 (Scheme.stalkClosedPointTo s.1) (hloc s) (coreArithmeticDef_2274 s)⟩
  have hinj : Function.Injective f := by
    intro s s' h
    have h' : (e s.polynomial_rings_prop_lem_22).1 = (e s'.polynomial_rings_prop_lem_22).1 := by
      have h'' := congrArg Subtype.val h
      exact h''
    have hc : s.polynomial_rings_prop_lem_22 = s'.polynomial_rings_prop_lem_22 := e.injective (Subtype.ext h')
    apply Subtype.ext
    refine (Scheme.Spec_stalkClosedPointTo_fromSpecStalk s.1).symm.trans
      (Eq.trans ?_ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk s'.1))
    exact schemes_curves_eq_lem_44 C hc _ (he s.polynomial_rings_prop_lem_22).1 (f s).2 _ _ (hloc s) (hloc s') (coreArithmeticDef_2274 s) (coreArithmeticDef_2274 s')
  have hsurj : Function.Surjective f := by
    rintro ⟨W, hP⟩
    set x := e.symm ⟨W, hP.1⟩ with h_step_hyp_6264
    have hx : (e x).1 = W := by simp [x]
    have hW : W.toSubring = localRing x := hx ▸ (he x).1
    obtain ⟨σ, hloc, hσ⟩ := schemes_curves_eq_lem_1230 C W hW hP
    let s : Spec (.of F) ⟶ C.X := Spec.map σ ≫ C.X.fromSpecStalk x
    have matrix_linear_exists_lem_288 : s (closedPoint _) = x := by
      change C.X.fromSpecStalk x ((Spec.map σ) (closedPoint (CommRingCat.of F))) = x
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (s ≫ C.hom)
    have h1 := scheme_eq_lem_84 C s φ hφ.symm
    have h2 : (Scheme.stalkClosedPointTo s).hom.comp (schemeDef_182 C (s (closedPoint _))) =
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
    rw [matrix_linear_exists_lem_288, hx]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun s => (he s.polynomial_rings_prop_lem_22).1⟩

end Arithmetic2.SmoothCurve
