import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs682

open CategoryTheory IsLocalRing

lemma convex_measure_mem_lem_6 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ∈ W)
    (hn : f ∉ W.nonunits) : f⁻¹ ∈ W := by
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at hn
  have h1 : W.valuation f = 1 := le_antisymm ((W.valuation_le_one_iff f).2 hf) hn
  rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]

lemma val_eq_lem_416 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ∈ W)
    (hf' : f⁻¹ ∈ W) (h0 : f ≠ 0) : W.valuation f = 1 := by
  have hu : IsUnit (⟨f, hf⟩ : W) :=
    ⟨⟨⟨f, hf⟩, ⟨f⁻¹, hf'⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩,
      rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

variable {𝒳 : Scheme.{0}}

def ι {R : Type} [CommRing R] (t : 𝒳 ⟶ Spec (.of R)) (x : 𝒳) : R →+* 𝒳.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ 𝒳.presheaf.germ ⊤ x trivial).hom

lemma schemes_curves_eq_lem_288 [IsIntegral 𝒳] {R : Type} [CommRing R] (t : 𝒳 ⟶ Spec (.of R)) (x : 𝒳) (a : R) :
    algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField (ι t x a) = constants_2 t a := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ 𝒳.presheaf.germ ⊤ x trivial ≫
    𝒳.presheaf.stalkSpecializes ((genericPoint_spec 𝒳).specializes trivial)).hom a = _
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  rfl


def CoreArithmeticNs3170 {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O)) (x : 𝒳) : Prop :=
  ∀ a ∈ maximalIdeal O, ι t x a ∈ maximalIdeal (𝒳.presheaf.stalk x)

section
variable {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O))

lemma ideal_mem_lem (x : 𝒳) (hx : CoreArithmeticNs3170 t x) : IsLocalHom ((𝒳.residue x).hom.comp (ι t x)) := by
  constructor
  intro a ha
  by_contra h
  have hm : a ∈ maximalIdeal O := (mem_maximalIdeal a).2 h
  have h0 := (residue_eq_zero_iff _).2 (hx a hm)
  have : (𝒳.residue x).hom.comp (ι t x) a = 0 := h0
  rw [this] at ha
  exact not_isUnit_zero ha

def mvpoly_poly_exists_of_ideal_prime_lem (x : 𝒳) (hx : CoreArithmeticNs3170 t x) : ResidueField O →+* 𝒳.residueField x :=
  haveI := ideal_mem_lem t x hx
  ResidueField.lift ((𝒳.residue x).hom.comp (ι t x))

lemma schemes_curves_eq_lem_1590 (x : 𝒳) (hx : CoreArithmeticNs3170 t x) (a : O) :
    mvpoly_poly_exists_of_ideal_prime_lem t x hx (residue O a) = 𝒳.residue x (ι t x a) := by
  have := ideal_mem_lem t x hx
  exact ResidueField.lift_residue_apply _ a

lemma schemes_curves_eq_lem_1806 (x : 𝒳) (hx : CoreArithmeticNs3170 t x) (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω]
    (φ : 𝒳.residueField x →+* Ω) (hφ : ∀ c, φ (mvpoly_poly_exists_of_ideal_prime_lem t x hx c) = algebraMap _ Ω c) :
    (Spec.map (CommRingCat.ofHom φ) ≫ 𝒳.fromSpecResidueField x) ≫ t =
      spec ((algebraMap (ResidueField O) Ω).comp (residue O)) := by
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  simp only [← Spec.map_comp]
  rw [Spec.map_inj]
  simp only [Category.assoc]
  erw [Scheme.Spec.algebraMap_residueFieldIso_inv_assoc]
  simp only [Scheme.residue_residueFieldMap_assoc]
  erw [Scheme.Hom.germ_stalkMap_assoc]
  ext a
  rw [CommRingCat.hom_ofHom, RingHom.comp_apply, ← hφ, schemes_curves_eq_lem_1590]
  rfl
end

section
variable {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O))

abbrev IsMvpolyPolyDerivEqZeroPred2 : Type := {x : 𝒳 // CoreArithmeticNs3170 t x ∧ ¬(t.stalkMap x).hom.FormallySmooth}

@[reducible] def IsNcardAbsLePred8 : ∀ y : IsMvpolyPolyDerivEqZeroPred2 t, Algebra (ResidueField O) (𝒳.residueField y.1) :=
  fun y => (mvpoly_poly_exists_of_ideal_prime_lem t y.1 y.2.1).toAlgebra

lemma card_le_of_matrix_lem_2 (ν : ℕ) (hν : ∀ (k : Type) [Field k] (s : Spec (.of k) ⟶ Spec (.of O)),
      {p : Spec (.of k) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.encard ≤ ν)
    (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω] :
    letI := IsNcardAbsLePred8 t
    ENat.card (Σ y : IsMvpolyPolyDerivEqZeroPred2 t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) ≤ ν := by
  let _ := IsNcardAbsLePred8 t
  set s := spec ((algebraMap (ResidueField O) Ω).comp (residue O))
  let j : (Σ y : IsMvpolyPolyDerivEqZeroPred2 t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) →
      {p : Spec (.of Ω) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint Ω))).hom.FormallySmooth} := fun h_step_hyp_21916 =>
    ⟨Spec.map (CommRingCat.ofHom h_step_hyp_21916.2.toRingHom) ≫ 𝒳.fromSpecResidueField h_step_hyp_21916.1.1, by
      refine ⟨schemes_curves_eq_lem_1806 t h_step_hyp_21916.1.1 h_step_hyp_21916.1.2.1 Ω _ (fun c => h_step_hyp_21916.2.commutes c), ?_⟩
      show ¬RingHom.FormallySmooth (t.stalkMap (𝒳.fromSpecResidueField h_step_hyp_21916.1.1
        (Spec.map (CommRingCat.ofHom h_step_hyp_21916.2.toRingHom) (IsLocalRing.closedPoint Ω)))).hom
      rw [Scheme.fromSpecResidueField_apply]
      exact h_step_hyp_21916.1.2.2⟩
  have hj : Function.Injective j := by
    rintro ⟨y, φ⟩ ⟨y', φ'⟩ h
    have h' : (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y.1, CommRingCat.ofHom φ.toRingHom⟩ =
        (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y'.1, CommRingCat.ofHom φ'.toRingHom⟩ :=
      congrArg Subtype.val h
    have h2 := (Scheme.SpecToEquivOfField Ω 𝒳).symm.injective h'
    rw [Scheme.SpecToEquivOfField_eq_iff] at h2
    obtain ⟨e1, e2⟩ := h2
    have : y = y' := Subtype.ext e1
    subst this
    simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom] at e2
    have matrix_linear_eq_lem_9940 := congrArg CommRingCat.Hom.hom e2
    have : φ = φ' := AlgHom.coe_ringHom_injective matrix_linear_eq_lem_9940
    subst this
    rfl
  calc _ ≤ ENat.card {p : Spec (.of Ω) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint Ω))).hom.FormallySmooth} :=
        ENat.card_le_card_of_injective hj
    _ ≤ ν := hν Ω s
end

lemma matrix_linear_eventually_of_ideal_lem [IsIntegral 𝒳] {T : Scheme.{0}} {π : 𝒳 ⟶ T} {U : 𝒳.Opens} {θ}
    (h : IsNodalChart π U θ) :
    genericPoint 𝒳 ∈ U := by
  obtain ⟨V, hUV, g, -⟩ := h
  exact g

open CategoryTheory IsLocalRing in
theorem ideal_exists_of_prime_lem : IsMatrixLinearEqPred1614 := by
  intro hK hD hE hP F _ _ C O ν d hO hd hM
  obtain ⟨𝒳, _, t, i, h_step_hyp_2004, h_step_hyp_61504, h_le_hyp_15198, hch, hν⟩ := hM
  have := h_step_hyp_2004
  have : Finite (ResidueField O) := (hD F O hO).2
  obtain ⟨e, he, hPa⟩ := hP F C O 𝒳 t i hO h_step_hyp_61504 h_le_hyp_15198
  have hPa := hPa d hd
  have hS := hK.sections
  have hC := hK.centre
  choose U θ hxU h_step_hyp_5980 using hch
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  let n := s.card
  let pt : Fin n → 𝒳 := fun k => (s.equivFin.symm k).1
  choose B θ' hB using fun k => hPa (U (pt k)) (θ (pt k)) (h_step_hyp_5980 (pt k))
  have hc : ∀ x : 𝒳, ∃ k, x ∈ U (pt k) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact ⟨s.equivFin ⟨z, hz⟩, by simpa [pt] using hxz⟩
  choose c hc using hc
  let centre : ValuationSubring C.field → 𝒳 := fun W =>
    Classical.epsilon fun x =>
      Dominates (W.comap e.toRingHom) (localRing (X := 𝒳) x : Set 𝒳.functionField)
  have h_step_hyp_52076 : ∀ W : ValuationSubring C.field, WittSubspaceWeightNs2 O W →
      Dominates (W.comap e.toRingHom) (localRing (centre W) : Set 𝒳.functionField) := by
    intro W hW
    refine Classical.epsilon_spec (p := fun x => Dominates (W.comap e.toRingHom)
      (localRing (X := 𝒳) x : Set 𝒳.functionField)) ?_
    refine (hC O 𝒳 t (W.comap e.toRingHom) fun a => ?_).exists
    rw [ValuationSubring.mem_comap]
    change e (constants_2 t a) ∈ W
    rw [he, hW]
    exact a.2
  have hloc : ∀ (x : 𝒳) (k : Fin n), x ∈ U (pt k) → ∀ f ∈ submoduleDef_2 (U (pt k)), f ∈ localRing x :=
    fun x k hx f hf => ((hS O 𝒳 t _ (matrix_linear_eventually_of_ideal_lem (h_step_hyp_5980 (pt k)))).2.1 f).1 hf x hx
  refine ⟨n, B, θ', fun W => c (centre W), fun k => (hB k).1, ?_, ?_⟩
  · intro W hW b hb
    have hb' : b ∈ e '' submoduleDef_2 (U (pt (c (centre W)))) := by rw [← (hB _).2.1]; exact hb
    obtain ⟨f, hf, rfl⟩ := hb'
    exact (h_step_hyp_52076 W hW).1 (hloc _ _ (hc _) f hf)
  · intro hh h_eq_hyp_6446
    have hmem : ∀ (k : Fin (ν + 1)) (y : IsMvpolyPolyDerivEqZeroPred2 t), e.symm (hh k (c y.1)) ∈ localRing y.1 := by
      intro k y
      have h1 : hh k (c y.1) ∈ e '' submoduleDef_2 (U (pt (c y.1))) := by
        rw [← (hB _).2.1]; exact h_eq_hyp_6446 k _
      obtain ⟨f, hf, hfe⟩ := h1
      rw [← hfe, RingEquiv.symm_apply_apply]
      exact hloc _ _ (hc _) f hf
    choose σ hσ using fun k y => RingHom.mem_range.1 (hmem k y)
    let _ := IsNcardAbsLePred8 t
    have hli := hE (ResidueField O) (IsMvpolyPolyDerivEqZeroPred2 t) (fun y => 𝒳.residueField y.1) ν (card_le_of_matrix_lem_2 t ν hν)
      (fun k y => 𝒳.residue y.1 (σ k y))
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := hli
    choose a ha using fun k => residue_surjective (g k)
    refine ⟨a, ⟨linear_recurrence_eq_lem_476, ?_⟩, ?_⟩
    · by_contra hu
      apply core_arithmetic_exists_lem_758
      rw [← ha, residue_eq_zero_iff, mem_maximalIdeal]
      exact hu
    intro W hW h_step_hyp_33510
    have hdom := h_step_hyp_52076 W hW
    have h_step_hyp_58940 : CoreArithmeticNs3170 t (centre W) := by
      intro a' ha'
      by_contra hn
      rw [notMem_maximalIdeal] at hn
      obtain ⟨u, hu⟩ := hn
      have hinv : (constants_2 t a')⁻¹ ∈ localRing (centre W) := by
        refine ⟨(↑u⁻¹ : 𝒳.presheaf.stalk (centre W)), ?_⟩
        rw [← schemes_curves_eq_lem_288, ← hu]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, Units.inv_mul, map_one]
      have h2 : e ((constants_2 t a')⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, he, ← map_inv₀, hW] at h2
      have h0 : (a' : F) ≠ 0 := by
        intro h0
        have : a' = 0 := Subtype.ext h0
        rw [this, map_zero] at hu
        exact u.ne_zero hu
      apply (mem_maximalIdeal a').1 ha'
      exact ⟨⟨a', ⟨(a' : F)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ h0),
        Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ¬(t.stalkMap (centre W)).hom.FormallySmooth := by
      intro polynomial_rings_eq_of_mvpoly_poly_lem_560
      obtain ⟨b, hb, coeff_ne_zero_of_val_lem, -, hinv⟩ := (hB (c (centre W))).2.2 (centre W) (hc _) polynomial_rings_eq_of_mvpoly_poly_lem_560
      have h1 := h_step_hyp_33510 (e b) (by
        show e b ∈ (B (c (centre W)) : Set C.field)
        rw [(hB _).2.1]; exact ⟨b, hb, rfl⟩)
      have h2 : e ((e.symm (d (e b) / θ' (c (centre W))))⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, RingEquiv.apply_symm_apply] at h2
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h1 with h0 | h0
      · apply coeff_ne_zero_of_val_lem; rw [h0, map_zero]
      · exact h0 h2
    let y : IsMvpolyPolyDerivEqZeroPred2 t := ⟨centre W, h_step_hyp_58940, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
    have hz := congrFun hg y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hz
    let z := ∑ k, ι t (centre W) (a k) * σ k y
    have hz' : z ∈ maximalIdeal _ := by
      rw [← residue_eq_zero_iff]
      have hk : ∀ k, g k • (𝒳.residue y.1 (σ k y) : 𝒳.residueField y.1) =
          𝒳.residue y.1 (ι t y.1 (a k) * σ k y) := by
        intro k
        rw [Algebra.smul_def, map_mul, ← ha k]
        change mvpoly_poly_exists_of_ideal_prime_lem t (centre W) h_step_hyp_58940 (residue O (a k)) * _ = _
        rw [schemes_curves_eq_lem_1590]
      simp only [hk] at hz
      change 𝒳.residue (centre W) z = 0
      rw [← hz, map_sum]
    have zmodDef_48 : (∑ k, a k • hh k) (c (centre W)) =
        e (algebraMap (𝒳.presheaf.stalk (centre W)) 𝒳.functionField z) := by
      rw [Finset.sum_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, schemes_curves_eq_lem_288, he, hσ k y, RingEquiv.apply_symm_apply]
      rfl
    show (∑ k, a k • hh k) (c (centre W)) ∈ W.nonunits
    rw [zmodDef_48]
    by_contra hn
    have h_log_height_finrank_le_hyp : algebraMap _ 𝒳.functionField z ∈ localRing (centre W) := ⟨z, rfl⟩
    have h_le_hyp_14420 : e (algebraMap _ 𝒳.functionField z) ∈ W := hdom.1 h_log_height_finrank_le_hyp
    have h_eq_hyp_3218 := convex_measure_mem_lem_6 W h_le_hyp_14420 hn
    have coeff_ne_zero_of_val_lem : algebraMap _ 𝒳.functionField z ≠ 0 := by
      intro h0
      apply hn
      rw [h0, map_zero]
      exact (ValuationSubring.mem_nonunits_iff_or _).2 (Or.inl rfl)
    have core_arithmetic_eq_lem_15176 : (W.comap e.toRingHom).valuation (algebraMap _ _ z) = 1 := by
      refine val_eq_lem_416 _ (hdom.1 h_log_height_finrank_le_hyp) ?_ coeff_ne_zero_of_val_lem
      rw [ValuationSubring.mem_comap]
      change e _ ∈ W
      rw [map_inv₀]
      exact h_eq_hyp_3218
    obtain ⟨w, hw⟩ := hdom.2 _ h_log_height_finrank_le_hyp core_arithmetic_eq_lem_15176
    have hzw : z * w = 1 := IsFractionRing.injective (𝒳.presheaf.stalk (centre W)) 𝒳.functionField
      (by rw [map_mul, hw, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, map_one])
    exact (mem_maximalIdeal z).1 hz' (isUnit_iff_exists_inv.2 ⟨w, hzw⟩)

end SchemesCurvesNs682


theorem SchemesCurvesNs682 : IsMatrixLinearEqPred1614 := by
  exact SchemesCurvesNs682.ideal_exists_of_prime_lem

end Arithmetic2.Parshin.Scheme
