import Proofs.Scheme.SchemeSheafNumberFieldEq4
import Proofs.Scheme.SchemeSheafIntermediateFieldIff
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEqZero
import Proofs.Scheme.SchemeIntermediateFieldNumberField25
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq4

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential AuxNs2369 TopologicalSpace
open scoped TensorProduct

open AuxNs4878 in
theorem AuxNs4878 : AuxNs1326 := by
  intro aux_sym_6199 hI E A _ _ _ _ _ _ C _ _ 𝒳 t i hM d hd U δ' h hch
  obtain ⟨_, e, hg, hc, hr, hloc, hrange⟩ := hI E A C 𝒳 t i hM
  have := hM.proper
  have hη : genericPoint 𝒳 ∈ U := hg ▸ h
  obtain ⟨V, hUV, hU, hV, δ, aux_sym_5513, h_step_17996, h_step_39059⟩ := hch
  let := (t.appLE V U hUV).hom.toAlgebra
  have hUne : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra A Γ(𝒳, U) := (aux_decl_26 t U).toAlgebra
  let γ : Γ(𝒳, U) →+* C.field := aux_decl_105 C i U h
  have hγ : ∀ a, e (𝒳.presheaf.germ U _ hη a) = γ a := hr U hη h
  have h_step_36745 : Function.Injective γ := fun a b hab =>
    germ_injective_of_isIntegral 𝒳 _ hη (e.injective (by rw [hγ, hγ, hab]))
  have h_step_24529 : ∀ a : A, γ (aux_decl_26 t U a) = algebraMap A C.field a := fun a => by
    rw [← hγ, ← hc]
    exact congrArg e (aux_eq_lem_3064 t U hη a)
  let ψ : Γ(𝒳, U) →ₐ[A] C.field := { γ with commutes' := h_step_24529 }
  have h_step_6001 : ∀ a, γ a ∈ ψ.range := fun a => ⟨a, rfl⟩
  obtain ⟨hS1, hS2, h_step_50159⟩ := aux_sym_6199.sections A 𝒳 t U hη
  obtain ⟨aux_sym_6639, aux_sym_2784⟩ := h_step_50159 hU
  obtain ⟨-, eL, h_step_47537⟩ := aux_sym_6199.fld_1081 E C
  have h_step_47652 := (aux_sym_6199.aux_sym_6782 𝒳).2.2 U hη
  have h_step_34580 : ∀ a : A, e (aux_sym_391 t a) = algebraMap E C.field (algebraMap A E a) := fun a => by
    rw [hc, IsScalarTower.algebraMap_apply A E C.field]
  have h_step_4310 : ∀ a : A, a ≠ 0 → aux_sym_391 t a ≠ 0 := fun a ha h0 => by
    have := h_step_34580 a
    rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap E C.field).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A E)] at this
    exact ha this
  have hmem : ∀ x f, f ∈ (eL x).1 ↔ e.symm f ∈ aux_sym_5398 (i x) := fun x f => by
    rw [← hloc x, e.apply_symm_apply]
    show f ∈ (eL x).1.toSubring ↔ _
    rw [(h_step_47537 x).1]
  have h_step_24503 : ∀ x, i x ∈ U → (ψ.range : Set C.field) ⊆ (eL x).1 := fun x hx b hb => by
    obtain ⟨s, rfl⟩ := hb
    refine (hmem x _).mpr ?_
    change e.symm (γ s) ∈ _
    rw [← hγ, e.symm_apply_apply]
    exact (h_step_47652 s _ hx).1
  have h_step_43002 : IsFractionRing ψ.range C.field := by
    have : FaithfulSMul ψ.range C.field :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm z)
    refine ⟨ψ.rangeRestrict a, ψ.rangeRestrict b, ?_⟩
    have : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [this, ← hab, map_div₀]
    exact congrArg₂ (· / ·) (hγ a) (hγ b)
  obtain ⟨θ, hφ⟩ := aux_sym_37 aux_sym_6199.cramer δ h_step_17996 h_step_39059 γ h_step_36745 (fun a => d (γ a)) (fun a b => by simp)
    (fun a b => by rw [map_mul, Derivation.leibniz]) (fun a => by
      obtain ⟨r, hr⟩ := aux_sym_363 U t hUV hη a
      obtain ⟨x, y, hxy⟩ := alg_hom_eq_lem_391 t r
      have : γ (algebraMap _ _ a) = algebraMap E C.field (algebraMap A E x / algebraMap A E y) := by
        rw [← hγ, map_div₀, ← h_step_34580, ← h_step_34580, ← map_div₀, ← hxy]
        exact congrArg e hr
      rw [this, Derivation.map_algebraMap])
  simp only [smul_eq_mul] at hφ
  have h_step_4835 : ¬ ∀ a, d (γ a) = 0 := by
    intro h
    apply hd
    ext z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := ψ.range) z
    rw [Derivation.zero_apply]
    have hy0 : algebraMap ψ.range C.field y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    refine Scheme.AuxNs4339.eq_zero_of_derivation_lem_52 d hy0 (div_mul_cancel₀ _ hy0) ?_ ?_
    · show d (x : C.field) = 0
      rw [← ha]; exact h a
    · show d (y : C.field) = 0
      rw [← hb]; exact h b
  have h_step_33380 : θ ≠ 0 := fun h0 => h_step_4835 fun a => by rw [hφ a, h0, mul_zero]
  have hex : ∃ b, γ (δ b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h_step_4835 fun a => by rw [hφ a, hc a, zero_mul]
  have h_step_20424 : ∀ a ∈ ψ.range, d a / θ ∈ ψ.range := by
    rintro _ ⟨x, rfl⟩
    change d (γ x) / θ ∈ _
    rw [hφ x, mul_div_cancel_right₀ _ h_step_33380]
    exact h_step_6001 _
  have hft : Algebra.FiniteType Γ(Spec (.of A), V) Γ(𝒳, U) := by
    obtain ⟨n, P, -⟩ := h_step_17996
    exact P.toGenerators.finiteType
  have h_step_46109 : ∀ W : ValuationSubring C.field, AuxNs2369.Over E W → (ψ.range : Set C.field) ⊆ W →
      ∃ x, i x ∈ U ∧ ∀ z, z ∈ W ↔ e.symm z ∈ aux_sym_5398 (i x) := by
    intro W hW h_step_41714
    let W' : ValuationSubring 𝒳.functionField := W.comap e.toRingHom
    have h_step_4171 : aux_decl_58 U ⊆ W' := by
      rintro _ ⟨_, s, rfl⟩
      show e _ ∈ W
      rw [hγ]
      exact h_step_41714 (h_step_6001 s)
    obtain ⟨y, hyU, h_step_1596, h_step_7465⟩ := aux_sym_2784 W' h_step_4171
    have hyr : y ∈ Set.range i := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (aux_iff_lem_1350 t U a y hyU).mp ((h_step_47652 _ y hyU).2.mp ?_) hay
      erw [aux_eq_lem_3064 t U hη a]
      refine ⟨h_step_4310 a ha, (hS2 _).mp (hS1 a) y hyU, ?_⟩
      apply h_step_7465 _ ((hS2 _).mp (hS1 a) y hyU)
      rw [Scheme.AuxNs3365.aux_lem_65 W' (h_step_4310 a ha)]
      constructor
      · show e (aux_sym_391 t a) ∈ W
        rw [h_step_34580]; exact hW _
      · show e (aux_sym_391 t a)⁻¹ ∈ W
        rw [map_inv₀, h_step_34580, ← map_inv₀]; exact hW _)
    obtain ⟨x, rfl⟩ := hyr
    have hVW : ∀ f ∈ (eL x).1, f ∈ W := fun f hf => by
      have := h_step_1596 ((hmem x f).mp hf)
      simpa [W'] using this
    refine ⟨x, hyU, fun z => ⟨fun hz => (hmem x z).mp ?_, fun hz => hVW z ((hmem x z).mpr hz)⟩⟩
    rcases (eL x).1.mem_or_inv_mem z with h | h
    · exact h
    by_cases h_step_18726 : z = 0
    · rw [h_step_18726]; exact zero_mem _
    have aux_sym_6589 : W'.valuation (e.symm z⁻¹) = 1 := by
      rw [Scheme.AuxNs3365.aux_lem_65 W' (by simpa using h_step_18726)]
      constructor
      · show e (e.symm z⁻¹) ∈ W
        simpa using hVW _ h
      · show e (e.symm z⁻¹)⁻¹ ∈ W
        simpa using hz
    have := h_step_7465 _ ((hmem x _).mp h) aux_sym_6589
    rw [hmem]; simpa using this
  refine ⟨ψ.range, θ, rfl, ⟨h_step_33380, ?_, h_step_43002, ?_, h_step_20424, ?_, ?_, ?_, ?_⟩, fun a => aux_sym_5513 a ▸ hφ a⟩
  · have : Algebra.FiniteType A Γ(𝒳, U) := RingHom.finiteType_algebraMap.mp (aux_lem_14955 t U hU)
    exact Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  · intro k _ _
    have aux_sym_10106 := aux_lem_27166 t U hM.reduced hU k
    let E : k ⊗[A] ψ.range ≃ₐ[A] Γ(𝒳, U) ⊗[A] k :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofInjective ψ h_step_36745).symm).trans
        (Algebra.TensorProduct.comm A k Γ(𝒳, U))
    exact isReduced_of_injective E.toAlgHom E.injective
  · intro W hW
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      Scheme.aux_lem_26851 aux_sym_6199.toAuxStruct70 _ _ _ δ γ hft h_step_39059 hex h_step_36745 W (fun b => hW (h_step_6001 b))
    refine ⟨γ u / γ (δ u), hu3, γ u, ?_⟩
    rw [hφ u]
    field_simp
  · intro z hz
    by_contra hn
    let I : Ideal Γ(𝒳, U) :=
      { carrier := {b | γ b * z ∈ ψ.range}
        add_mem' := fun {a b} ha hb => by
          show γ (a + b) * z ∈ ψ.range
          rw [map_add, add_mul]
          exact add_mem ha hb
        zero_mem' := by
          show γ 0 * z ∈ ψ.range
          rw [map_zero, zero_mul]
          exact zero_mem _
        smul_mem' := fun c a ha => by
          show γ (c * a) * z ∈ ψ.range
          rw [map_mul, mul_assoc]
          exact mul_mem (h_step_6001 c) ha }
    obtain ⟨p, hp, hIp, hpd⟩ := I.exists_le_prime_disjoint ((nonZeroDivisors A).map (aux_decl_26 t U)) (by
      rw [Set.disjoint_left]
      rintro _ hb ⟨c, hc, rfl⟩
      refine hn ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
      rw [Algebra.smul_def, ← h_step_24529]
      exact hb)
    let y : 𝒳 := hU.fromSpec (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U))
    have hyU : y ∈ U := by
      have : y ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hyb : ∀ s : Γ(𝒳, U), y ∈ 𝒳.basicOpen s ↔ s ∉ p := fun s => by
      change (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U)) ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen s ↔ _
      rw [hU.fromSpec_preimage_basicOpen]
      rfl
    obtain ⟨x, hx⟩ := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (aux_iff_lem_1350 t U a y hyU).mp ((hyb _).mpr fun hap => ?_) hay
      exact Set.disjoint_left.mp hpd hap ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩)
    have hzx := (hmem x z).mp (hz _ (eL x).2 (h_step_24503 x (hx ▸ hyU)))
    rw [hx] at hzx
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, h_step_32981, _, b, hb⟩ := aux_sym_6639 y hyU _ hzx
    refine (hyb s).mp ((h_step_47652 s y hyU).2.mp ⟨hs0, (h_step_47652 s y hyU).1, h_step_32981⟩) (hIp ⟨b, ?_⟩)
    change γ b = γ s * z
    rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
  · intro W h_step_24275 hW z hz
    obtain ⟨x, hx, hWx⟩ := h_step_46109 W h_step_24275 hW
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, h_step_32981, _, b, hb⟩ := aux_sym_6639 _ hx _ ((hWx z).mp hz)
    have hb' : γ b = γ s * z := by rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
    have h_step_52723 : γ s ≠ 0 := by rw [← hγ]; simpa using hs0
    have hsi : (γ s)⁻¹ ∈ W := by rw [hWx, ← hγ]; simpa using h_step_32981
    have h1 : d (γ s * z) / θ ∈ W := hW (h_step_20424 _ (hb' ▸ h_step_6001 b))
    have h2 : d (γ s) / θ ∈ W := hW (h_step_20424 _ (h_step_6001 s))
    have heq : d z / θ = (γ s)⁻¹ * (d (γ s * z) / θ - z * (d (γ s) / θ)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact mul_mem hsi (sub_mem h1 (mul_mem hz h2))
  · intro W h_step_24275 hW
    obtain ⟨x, hx, hWx⟩ := h_step_46109 W h_step_24275 hW
    have h_step_27032 := (formallySmooth_stalkMap_iff V hV U hU hUV hx).mp (aux_lem_163 C hM.fibre x)
    have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
    have h_step_10667 : δ ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hex
      exact hb (by simp)
    obtain ⟨b, hb⟩ := Scheme.aux_lem_21556 aux_sym_6199.toAuxStruct70 _ _ δ h_step_17996 h_step_10667 (hU.primeIdealOf ⟨_, hx⟩).asIdeal h_step_27032
    have hbo : i x ∈ 𝒳.basicOpen (δ b) := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen] at hb
      have hb' : hU.fromSpec (hU.primeIdealOf ⟨_, hx⟩) ∈ 𝒳.basicOpen (δ b) := hb
      rwa [hU.fromSpec_primeIdealOf] at hb'
    obtain ⟨h0, -, hinv⟩ := (h_step_47652 _ _ hx).2.mpr hbo
    have h_step_51736 : γ (δ b) ≠ 0 := by rw [← hγ]; simpa using h0
    refine ⟨γ b, h_step_6001 b, by rw [hφ]; exact mul_ne_zero h_step_51736 h_step_33380, ?_⟩
    have : θ / d (γ b) = (γ (δ b))⁻¹ := by rw [hφ]; field_simp
    rw [this, hWx, ← hγ]
    simpa using hinv

end aux_sym_5167.AuxNs6225.aux_sym_956
