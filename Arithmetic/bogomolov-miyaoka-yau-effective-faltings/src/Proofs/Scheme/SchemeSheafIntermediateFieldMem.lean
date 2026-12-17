import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs4898

open CategoryTheory IsLocalRing

lemma aux_lem_242 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ∈ W)
    (hn : f ∉ W.nonunits) : f⁻¹ ∈ W := by
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at hn
  have h1 : W.valuation f = 1 := le_antisymm ((W.valuation_le_one_iff f).2 hf) hn
  rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]

lemma aux_eq_lem_15137 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ∈ W)
    (hf' : f⁻¹ ∈ W) (h0 : f ≠ 0) : W.valuation f = 1 := by
  have hu : IsUnit (⟨f, hf⟩ : W) :=
    ⟨⟨⟨f, hf⟩, ⟨f⁻¹, hf'⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩,
      rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

variable {𝒳 : Scheme.{0}}

def ι {R : Type} [CommRing R] (t : 𝒳 ⟶ Spec (.of R)) (x : 𝒳) : R →+* 𝒳.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ 𝒳.presheaf.germ ⊤ x trivial).hom

lemma alg_hom_lem_16 [IsIntegral 𝒳] {R : Type} [CommRing R] (t : 𝒳 ⟶ Spec (.of R)) (x : 𝒳) (a : R) :
    algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField (ι t x a) = aux_sym_391 t a := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ 𝒳.presheaf.germ ⊤ x trivial ≫
    𝒳.presheaf.stalkSpecializes ((genericPoint_spec 𝒳).specializes trivial)).hom a = _
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  rfl


def aux_sym_8606 {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O)) (x : 𝒳) : Prop :=
  ∀ a ∈ maximalIdeal O, ι t x a ∈ maximalIdeal (𝒳.presheaf.stalk x)

section
variable {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O))

lemma aux_lem_177 (x : 𝒳) (hx : aux_sym_8606 t x) : IsLocalHom ((𝒳.residue x).hom.comp (ι t x)) := by
  constructor
  intro a ha
  by_contra h
  have hm : a ∈ maximalIdeal O := (mem_maximalIdeal a).2 h
  have h0 := (residue_eq_zero_iff _).2 (hx a hm)
  have : (𝒳.residue x).hom.comp (ι t x) a = 0 := h0
  rw [this] at ha
  exact not_isUnit_zero ha

def aux_sym_299 (x : 𝒳) (hx : aux_sym_8606 t x) : ResidueField O →+* 𝒳.residueField x :=
  haveI := aux_lem_177 t x hx
  ResidueField.lift ((𝒳.residue x).hom.comp (ι t x))

lemma aux_eq_lem_6456 (x : 𝒳) (hx : aux_sym_8606 t x) (a : O) :
    aux_sym_299 t x hx (residue O a) = 𝒳.residue x (ι t x a) := by
  have := aux_lem_177 t x hx
  exact ResidueField.lift_residue_apply _ a

lemma scheme_alg_hom_of_ring_hom_lem (x : 𝒳) (hx : aux_sym_8606 t x) (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω]
    (φ : 𝒳.residueField x →+* Ω) (hφ : ∀ c, φ (aux_sym_299 t x hx c) = algebraMap _ Ω c) :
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
  rw [CommRingCat.hom_ofHom, RingHom.comp_apply, ← hφ, aux_eq_lem_6456]
  rfl
end

section
variable {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O))

abbrev auxDef_6742 : Type := {x : 𝒳 // aux_sym_8606 t x ∧ ¬(t.stalkMap x).hom.FormallySmooth}

@[reducible] def auxDef_4160 : ∀ y : auxDef_6742 t, Algebra (ResidueField O) (𝒳.residueField y.1) :=
  fun y => (aux_sym_299 t y.1 y.2.1).toAlgebra

lemma aux_lem_451 (ν : ℕ) (hν : ∀ (k : Type) [Field k] (s : Spec (.of k) ⟶ Spec (.of O)),
      {p : Spec (.of k) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.encard ≤ ν)
    (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω] :
    letI := auxDef_4160 t
    ENat.card (Σ y : auxDef_6742 t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) ≤ ν := by
  let _ := auxDef_4160 t
  set s := spec ((algebraMap (ResidueField O) Ω).comp (residue O))
  let j : (Σ y : auxDef_6742 t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) →
      {p : Spec (.of Ω) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint Ω))).hom.FormallySmooth} := fun h_step_19377 =>
    ⟨Spec.map (CommRingCat.ofHom h_step_19377.2.toRingHom) ≫ 𝒳.fromSpecResidueField h_step_19377.1.1, by
      refine ⟨scheme_alg_hom_of_ring_hom_lem t h_step_19377.1.1 h_step_19377.1.2.1 Ω _ (fun c => h_step_19377.2.commutes c), ?_⟩
      show ¬RingHom.FormallySmooth (t.stalkMap (𝒳.fromSpecResidueField h_step_19377.1.1
        (Spec.map (CommRingCat.ofHom h_step_19377.2.toRingHom) (IsLocalRing.closedPoint Ω)))).hom
      rw [Scheme.fromSpecResidueField_apply]
      exact h_step_19377.1.2.2⟩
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
    have aux_sym_7858 := congrArg CommRingCat.Hom.hom e2
    have : φ = φ' := AlgHom.coe_ringHom_injective aux_sym_7858
    subst this
    rfl
  calc _ ≤ ENat.card {p : Spec (.of Ω) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint Ω))).hom.FormallySmooth} :=
        ENat.card_le_card_of_injective hj
    _ ≤ ν := hν Ω s
end

lemma aux_lem_27281 [IsIntegral 𝒳] {T : Scheme.{0}} {π : 𝒳 ⟶ T} {U : 𝒳.Opens} {θ}
    (h : IsNodalChart2 π U θ) :
    genericPoint 𝒳 ∈ U := by
  obtain ⟨V, hUV, g, -⟩ := h
  exact g

open CategoryTheory IsLocalRing in
theorem aux_decl_21 : auxDef_11532 := by
  intro hK hD hE hP F _ _ C O ν d hO hd hM
  obtain ⟨𝒳, _, t, i, h_step_1732, h_step_54421, h_step_55255, hch, hν⟩ := hM
  have := h_step_1732
  have : Finite (ResidueField O) := (hD F O hO).2
  obtain ⟨e, he, hPa⟩ := hP F C O 𝒳 t i hO h_step_54421 h_step_55255
  have hPa := hPa d hd
  have hS := hK.sections
  have hC := hK.centre
  choose U θ hxU h_step_5232 using hch
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  let n := s.card
  let pt : Fin n → 𝒳 := fun k => (s.equivFin.symm k).1
  choose B θ' hB using fun k => hPa (U (pt k)) (θ (pt k)) (h_step_5232 (pt k))
  have hc : ∀ x : 𝒳, ∃ k, x ∈ U (pt k) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact ⟨s.equivFin ⟨z, hz⟩, by simpa [pt] using hxz⟩
  choose c hc using hc
  let centre : ValuationSubring C.field → 𝒳 := fun W =>
    Classical.epsilon fun x =>
      AuxNs4911 (W.comap e.toRingHom) (aux_sym_5398 (X := 𝒳) x : Set 𝒳.functionField)
  have h_step_46109 : ∀ W : ValuationSubring C.field, AuxNs4698 O W →
      AuxNs4911 (W.comap e.toRingHom) (aux_sym_5398 (centre W) : Set 𝒳.functionField) := by
    intro W hW
    refine Classical.epsilon_spec (p := fun x => AuxNs4911 (W.comap e.toRingHom)
      (aux_sym_5398 (X := 𝒳) x : Set 𝒳.functionField)) ?_
    refine (hC O 𝒳 t (W.comap e.toRingHom) fun a => ?_).exists
    rw [ValuationSubring.mem_comap]
    change e (aux_sym_391 t a) ∈ W
    rw [he, hW]
    exact a.2
  have hloc : ∀ (x : 𝒳) (k : Fin n), x ∈ U (pt k) → ∀ f ∈ aux_decl_58 (U (pt k)), f ∈ aux_sym_5398 x :=
    fun x k hx f hf => ((hS O 𝒳 t _ (aux_lem_27281 (h_step_5232 (pt k)))).2.1 f).1 hf x hx
  refine ⟨n, B, θ', fun W => c (centre W), fun k => (hB k).1, ?_, ?_⟩
  · intro W hW b hb
    have hb' : b ∈ e '' aux_decl_58 (U (pt (c (centre W)))) := by rw [← (hB _).2.1]; exact hb
    obtain ⟨f, hf, rfl⟩ := hb'
    exact (h_step_46109 W hW).1 (hloc _ _ (hc _) f hf)
  · intro hh h_step_37174
    have hmem : ∀ (k : Fin (ν + 1)) (y : auxDef_6742 t), e.symm (hh k (c y.1)) ∈ aux_sym_5398 y.1 := by
      intro k y
      have h1 : hh k (c y.1) ∈ e '' aux_decl_58 (U (pt (c y.1))) := by
        rw [← (hB _).2.1]; exact h_step_37174 k _
      obtain ⟨f, hf, hfe⟩ := h1
      rw [← hfe, RingEquiv.symm_apply_apply]
      exact hloc _ _ (hc _) f hf
    choose σ hσ using fun k y => RingHom.mem_range.1 (hmem k y)
    let _ := auxDef_4160 t
    have hli := hE (ResidueField O) (auxDef_6742 t) (fun y => 𝒳.residueField y.1) ν (aux_lem_451 t ν hν)
      (fun k y => 𝒳.residue y.1 (σ k y))
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, aux_sym_5270, aux_sym_6142⟩ := hli
    choose a ha using fun k => residue_surjective (g k)
    refine ⟨a, ⟨aux_sym_5270, ?_⟩, ?_⟩
    · by_contra hu
      apply aux_sym_6142
      rw [← ha, residue_eq_zero_iff, mem_maximalIdeal]
      exact hu
    intro W hW h_step_29503
    have hdom := h_step_46109 W hW
    have h_step_52168 : aux_sym_8606 t (centre W) := by
      intro a' ha'
      by_contra hn
      rw [notMem_maximalIdeal] at hn
      obtain ⟨u, hu⟩ := hn
      have hinv : (aux_sym_391 t a')⁻¹ ∈ aux_sym_5398 (centre W) := by
        refine ⟨(↑u⁻¹ : 𝒳.presheaf.stalk (centre W)), ?_⟩
        rw [← alg_hom_lem_16, ← hu]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, Units.inv_mul, map_one]
      have h2 : e ((aux_sym_391 t a')⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, he, ← map_inv₀, hW] at h2
      have h0 : (a' : F) ≠ 0 := by
        intro h0
        have : a' = 0 := Subtype.ext h0
        rw [this, map_zero] at hu
        exact u.ne_zero hu
      apply (mem_maximalIdeal a').1 ha'
      exact ⟨⟨a', ⟨(a' : F)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ h0),
        Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    have aux_sym_4595 : ¬(t.stalkMap (centre W)).hom.FormallySmooth := by
      intro aux_sym_4595
      obtain ⟨b, hb, aux_sym_8036, -, hinv⟩ := (hB (c (centre W))).2.2 (centre W) (hc _) aux_sym_4595
      have h1 := h_step_29503 (e b) (by
        show e b ∈ (B (c (centre W)) : Set C.field)
        rw [(hB _).2.1]; exact ⟨b, hb, rfl⟩)
      have h2 : e ((e.symm (d (e b) / θ' (c (centre W))))⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, RingEquiv.apply_symm_apply] at h2
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h1 with h0 | h0
      · apply aux_sym_8036; rw [h0, map_zero]
      · exact h0 h2
    let y : auxDef_6742 t := ⟨centre W, h_step_52168, aux_sym_4595⟩
    have hz := congrFun hg y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hz
    let z := ∑ k, ι t (centre W) (a k) * σ k y
    have hz' : z ∈ maximalIdeal _ := by
      rw [← residue_eq_zero_iff]
      have hk : ∀ k, g k • (𝒳.residue y.1 (σ k y) : 𝒳.residueField y.1) =
          𝒳.residue y.1 (ι t y.1 (a k) * σ k y) := by
        intro k
        rw [Algebra.smul_def, map_mul, ← ha k]
        change aux_sym_299 t (centre W) h_step_52168 (residue O (a k)) * _ = _
        rw [aux_eq_lem_6456]
      simp only [hk] at hz
      change 𝒳.residue (centre W) z = 0
      rw [← hz, map_sum]
    have aux_sym_1515 : (∑ k, a k • hh k) (c (centre W)) =
        e (algebraMap (𝒳.presheaf.stalk (centre W)) 𝒳.functionField z) := by
      rw [Finset.sum_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, alg_hom_lem_16, he, hσ k y, RingEquiv.apply_symm_apply]
      rfl
    show (∑ k, a k • hh k) (c (centre W)) ∈ W.nonunits
    rw [aux_sym_1515]
    by_contra hn
    have h_step_8231 : algebraMap _ 𝒳.functionField z ∈ aux_sym_5398 (centre W) := ⟨z, rfl⟩
    have h_step_52143 : e (algebraMap _ 𝒳.functionField z) ∈ W := hdom.1 h_step_8231
    have h_step_18306 := aux_lem_242 W h_step_52143 hn
    have aux_sym_8036 : algebraMap _ 𝒳.functionField z ≠ 0 := by
      intro h0
      apply hn
      rw [h0, map_zero]
      exact (ValuationSubring.mem_nonunits_iff_or _).2 (Or.inl rfl)
    have aux_sym_6589 : (W.comap e.toRingHom).valuation (algebraMap _ _ z) = 1 := by
      refine aux_eq_lem_15137 _ (hdom.1 h_step_8231) ?_ aux_sym_8036
      rw [ValuationSubring.mem_comap]
      change e _ ∈ W
      rw [map_inv₀]
      exact h_step_18306
    obtain ⟨w, hw⟩ := hdom.2 _ h_step_8231 aux_sym_6589
    have hzw : z * w = 1 := IsFractionRing.injective (𝒳.presheaf.stalk (centre W)) 𝒳.functionField
      (by rw [map_mul, hw, mul_inv_cancel₀ aux_sym_8036, map_one])
    exact (mem_maximalIdeal z).1 hz' (isUnit_iff_exists_inv.2 ⟨w, hzw⟩)

end AuxNs4898


theorem AuxNs4898 : auxDef_11532 := by
  exact AuxNs4898.aux_decl_21

end aux_sym_5167.AuxNs6225.Scheme
