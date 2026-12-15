import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs882
open CategoryTheory AlgebraicGeometry SmoothCurve

variable {F : Type} [Field F] (M : SchemesCurvesPointsNs F)

def IsCoreArithmeticEqPred10 : M.X.presheaf.stalk (genericPoint M.X) ⟶ .of F := CommRingCat.ofHom M.ι

def IsConvexMeasureExistsPred2 : Spec (.of F) ⟶ M.X :=
  Spec.map (IsCoreArithmeticEqPred10 M) ≫ M.X.fromSpecStalk (genericPoint M.X)

def core_arithmetic_eq_lem_236 (y : M.X) : M.X.presheaf.stalk y ⟶ .of F :=
  M.X.presheaf.stalkSpecializes ((genericPoint_spec M.X).specializes trivial) ≫
    IsCoreArithmeticEqPred10 M

theorem schemes_curves_eq_lem_436 (y : M.X) (a : M.X.presheaf.stalk y) : core_arithmetic_eq_lem_236 M y a = M.ι (algebraMap _ _ a) := rfl

theorem scheme_iff_lem_24 (y : M.X) : Spec.map (core_arithmetic_eq_lem_236 M y) ≫ M.X.fromSpecStalk y = IsConvexMeasureExistsPred2 M := by
  rw [core_arithmetic_eq_lem_236, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, IsConvexMeasureExistsPred2]

theorem core_arithmetic_iff_lem_306 {y : M.X} {x : F} : x ∈ M.CoreArithmeticNs16 y ↔ ∃ a, core_arithmetic_eq_lem_236 M y a = x := by
  simp [SchemesCurvesPointsNs.CoreArithmeticNs16, localRing, ← schemes_curves_eq_lem_436]

theorem inj_mem_lem_18 (y : M.X) : Function.Injective (core_arithmetic_eq_lem_236 M y) :=
  M.ι.injective.comp (IsFractionRing.injective (M.X.presheaf.stalk y) M.X.functionField)

def ev {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Γ(M.X, U) ⟶ .of F :=
  M.X.presheaf.germ U _ h ≫ IsCoreArithmeticEqPred10 M

theorem matrix_linear_eq_lem_11338 {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) :
    Spec.map (ev M h) ≫ hU.fromSpec = IsConvexMeasureExistsPred2 M := by
  rw [ev, Spec.map_comp, Category.assoc, IsConvexMeasureExistsPred2, ← hU.fromSpecStalk_eq_fromSpecStalk h]
  rfl

theorem inj_mem_lem_8 {U : M.X.Opens} (h : genericPoint M.X ∈ U) : M.ι '' submoduleDef_2 U = (ev M h).hom.range := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨h, a, rfl⟩, rfl⟩

theorem inj_eq_lem_450 {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Function.Injective (ev M h) :=
  M.ι.injective.comp (germ_injective_of_isIntegral M.X _ h)

theorem core_arithmetic_eq_lem_2342 (p : Spec (.of F)) : IsConvexMeasureExistsPred2 M p = genericPoint M.X := by
  rw [IsConvexMeasureExistsPred2, Scheme.Hom.comp_apply]
  convert Scheme.fromSpecStalk_closedPoint (X := M.X) (x := genericPoint M.X)
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum M.X.functionField) _ _)

instance : IsDominant (IsConvexMeasureExistsPred2 M) := by
  refine ⟨Dense.mono (s₁ := {genericPoint M.X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨IsLocalRing.closedPoint F, core_arithmetic_eq_lem_2342 M _⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec M.X).def

instance : M.X.IsSeparated := ⟨by
  rw [← Limits.terminal.comp_from M.b]
  infer_instance⟩

theorem schemes_curves_iff_lem_150 {F' : Type} [Field F'] (i : F →+* F') (M' : SchemesCurvesPointsNs F') (π : M'.X ⟶ M.X) (y : M'.X) :
    (∀ a : M.X.presheaf.stalk (π y), M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))) ↔
      IsConvexMeasureExistsPred2 M' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ IsConvexMeasureExistsPred2 M := by
  rw [← scheme_iff_lem_24 M' y, ← scheme_iff_lem_24 M (π y), Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h
    ext a
    exact h a
  · intro h a
    exact congrArg (fun f => f.hom a) h

def CombinatoricsGraphNs12 (W : ValuationSubring F) (y : M.X) : Prop := Dominates W (M.CoreArithmeticNs16 y : Set F)

theorem convex_measure_iff_lem_290 (y : M.X) : ∃ W, CombinatoricsGraphNs12 M W y := by
  let A : LocalSubring F := .range (core_arithmetic_eq_lem_236 M y).hom
  obtain ⟨W, hW⟩ := A.exists_le_valuationSubring
  obtain ⟨h, hl⟩ := LocalSubring.le_def.1 hW
  have e : ∀ x, x ∈ M.CoreArithmeticNs16 y ↔ x ∈ A.toSubring := fun x => by
    rw [core_arithmetic_iff_lem_306]; rfl
  refine ⟨W, fun x hx => h ((e x).1 hx), fun f hf h1 => ?_⟩
  have hu : IsUnit (Subring.inclusion h ⟨f, (e f).1 hf⟩) := (W.valuation_eq_one_iff ⟨f, h ((e f).1 hf)⟩).2 h1
  obtain ⟨u, hu⟩ := (hl.1 _ hu).exists_right_inv
  have : f * u = 1 := congrArg Subtype.val hu
  rw [← eq_inv_of_mul_eq_one_right this]
  exact (e _).2 u.2

theorem val_eq_lem_340 {K : Type} [Field K] (W : ValuationSubring F) (i : K →+* F) {f : K}
    (h : (W.comap i).valuation f = 1) : W.valuation (i f) = 1 := by
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => by simp [e] at h
  have h1 : f ∈ W.comap i := ((W.comap i).valuation_le_one_iff f).1 h.le
  have h2 : f⁻¹ ∈ W.comap i := ((W.comap i).valuation_le_one_iff _).1 (by simp [h])
  have h3 := (W.valuation_le_one_iff _).2 h1
  have h4 := (W.valuation_le_one_iff (i f⁻¹)).2 h2
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using linear_recurrence_eq_lem_96)] at h4
  exact le_antisymm h3 h4

theorem schemes_curves_mem_lem_50 {W : ValuationSubring F} {y : M.X} (h : CombinatoricsGraphNs12 M W y) {U : M.X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint M.X ∈ U) (hA : M.ι '' submoduleDef_2 U ⊆ W) : y ∈ U := by
  have d : Dominates (W.comap M.ι) (localRing y) := by
    refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf h1 => ?_⟩
    obtain ⟨g, hg, e⟩ := h.2 _ ⟨f, hf, rfl⟩ (val_eq_lem_340 W _ h1)
    rwa [M.ι.injective (e.trans (map_inv₀ _ _).symm)] at hg
  obtain ⟨h1, -, h2⟩ := SchemesCurvesNs776 ℚ M.X M.b U hη
  have hs : submoduleDef_2 U ⊆ W.comap M.ι := fun x hx => hA ⟨x, hx, rfl⟩
  obtain ⟨x, hx, derivDef_58⟩ := (h2 hU).2 _ hs
  exact ((SchemesCurvesNs774 ℚ M.X M.b (W.comap M.ι) fun a => hs (h1 a)).unique derivDef_58 d) ▸ hx

theorem CombinatoricsGraphNs12.convex_measure_mem_lem_12 {M : SchemesCurvesPointsNs F} {W : ValuationSubring F} {y : M.X} (h : CombinatoricsGraphNs12 M W y) {U : M.X.Opens} {A : Subring F}
    (hU : M.IsChart U A) (hA : A ≤ W.toSubring) : y ∈ U := schemes_curves_mem_lem_50 M h hU.1 hU.2.1 (hU.2.2.1 ▸ hA)

theorem schemes_curves_mem_lem_198 {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) : M.IsChart U (ev M h).hom.range := by
  refine ⟨hU, h, inj_mem_lem_8 M h, fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩⟩
  · have hx' : x ∈ M.ι '' submoduleDef_2 U := by rw [inj_mem_lem_8 M h]; exact hx
    obtain ⟨g, hg, rfl⟩ := hx'
    exact ⟨g, ((SchemesCurvesNs776 ℚ M.X M.b U h).2.1 g).1 hg y hy, rfl⟩
  · obtain ⟨W, hW⟩ := convex_measure_iff_lem_290 M y
    refine schemes_curves_mem_lem_50 M hW hU h ?_
    rw [inj_mem_lem_8 M h]
    exact fun x hx => hW.1 (hy hx)

theorem schemes_curves_eq_lem_1428 {X : Scheme.{0}} {B : CommRingCat.{0}} (a : Spec B ⟶ X) [IsOpenImmersion a] :
    ∃ e : Γ(X, a.opensRange) ⟶ B, Function.Bijective e ∧ Spec.map e ≫ (isAffineOpen_opensRange a).fromSpec = a := by
  let j := IsOpenImmersion.isoOfRangeEq a (isAffineOpen_opensRange a).fromSpec
    (by rw [IsAffineOpen.range_fromSpec]; rfl)
  obtain ⟨e, he⟩ := Spec.map_surjective j.hom
  have : IsIso (Spec.map e) := he ▸ inferInstance
  refine ⟨e, ?_, by rw [he]; exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  have : IsIso e := isIso_SpecMap_iff.1 this |> fun h => (ConcreteCategory.isIso_iff_bijective e).2 h
  exact ConcreteCategory.bijective_of_isIso e

theorem schemes_curves_prop_of_closed_scheme_lem_44 {P : Scheme.{0}} (c : M.X ⟶ P) [IsClosedImmersion c] {B : CommRingCat.{0}} (a : Spec B ⟶ P)
    [IsOpenImmersion a] (φ : B ⟶ .of F) (h : Spec.map φ ≫ a = IsConvexMeasureExistsPred2 M ≫ c) :
    M.IsChart (c ⁻¹ᵁ a.opensRange) φ.hom.range := by
  have hV := isAffineOpen_opensRange a
  have hU : IsAffineOpen (c ⁻¹ᵁ a.opensRange) := hV.preimage c
  have hη : genericPoint M.X ∈ c ⁻¹ᵁ a.opensRange := by
    obtain ⟨p⟩ : Nonempty (Spec (.of F)) := inferInstance
    refine ⟨Spec.map φ p, ?_⟩
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, core_arithmetic_eq_lem_2342]
  obtain ⟨e, he, ha⟩ := schemes_curves_eq_lem_1428 a
  have key : c.app a.opensRange ≫ ev M hη = e ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ha, h,
      c.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec c hV hU, ← Category.assoc, matrix_linear_eq_lem_11338]
  convert schemes_curves_mem_lem_198 M hU hη using 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := he.2 b
    exact ⟨_, congrArg (fun f => f.hom b) key⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := c.app_surjective _ hV b
    exact ⟨_, congrArg (fun f => f.hom b) key.symm⟩

theorem schemes_curves_eq_lem_918 {U : M.X.Opens} {A : Subring F} (h : M.IsChart U A) : ∃ χ : Spec (.of A) ⟶ M.X,
    IsOpenImmersion χ ∧ Set.range χ = U ∧ Spec.map (CommRingCat.ofHom A.subtype) ≫ χ = IsConvexMeasureExistsPred2 M := by
  obtain ⟨hU, hη, hA, -⟩ := h
  rw [inj_mem_lem_8 M hη] at hA
  have hA := SetLike.coe_injective hA
  subst hA
  let e : Γ(M.X, U) ≅ .of (ev M hη).hom.range := (RingEquiv.ofBijective (ev M hη).hom.rangeRestrict
    ⟨fun a b h => inj_eq_lem_450 M hη (congrArg Subtype.val h), (ev M hη).hom.rangeRestrict_surjective⟩).toCommRingCatIso
  refine ⟨Spec.map e.hom ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, (Spec.map e.hom).surjective.range_comp, hU.range_fromSpec]
  · rw [← Category.assoc, ← Spec.map_comp, ← matrix_linear_eq_lem_11338 M hU hη]
    rfl

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs882
