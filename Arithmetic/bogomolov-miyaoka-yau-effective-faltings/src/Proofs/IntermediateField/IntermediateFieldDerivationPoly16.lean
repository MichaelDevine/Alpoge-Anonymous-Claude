import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657

namespace IntermediateFieldDerivationNs8

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem of_alg_hom_complex_lem_7 {σ τ : Ω ≃ₐ[ℂ] Ω} (hσ : aux_sym_57 F σ) (hτ : aux_sym_57 F τ) : aux_sym_57 F ⇑(σ * τ) := by
  obtain ⟨a, ha⟩ := hσ
  obtain ⟨b, hb⟩ := hτ
  exact ⟨b.trans a, fun c => by simp [ha, hb]⟩

theorem alg_hom_complex_lem_8 : aux_sym_57 F ⇑(1 : Ω ≃ₐ[ℂ] Ω) := ⟨RingEquiv.refl F, fun c => by simp⟩

variable (F) in
def algHomComplexDef_24 (x : Ω) : Set Ω := {y | ∃ σ : Ω ≃ₐ[ℂ] Ω, aux_sym_57 F σ ∧ σ x = y}

theorem of_derivation_complex_lem_3 [AuxNs699 Ω F] (hU : AuxNs374) (hO : derivationRingHomAlgHomDef_2) (hg : 2 ≤ aux_sym_2928 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * aux_sym_2928 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, aux_sym_9993 d → Flat F d → d = 0)
    (x : Ω) : (algHomComplexDef_24 F x).Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  have hσ : ∀ n, ∃ σ : Ω ≃ₐ[ℂ] Ω, aux_sym_57 F σ ∧ σ x = f n := fun n => (f n).2
  choose σ hl hx using hσ
  obtain ⟨Ω', F', _, _, _, _, _, i, e, j, j', hi, he, H⟩ := hU Ω F hg σ hl
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  obtain ⟨μ, hμ⟩ : e x ∈ Set.range i := hr ▸ Set.mem_range_self x
  refine H x μ hμ.symm (Set.Subsingleton.finite fun m hm n hn => f.injective (Subtype.ext ?_))
  rw [← hx m, ← hx n]
  exact hm.trans hn.symm

theorem mem_of_derivation_alg_hom_lem_7 [AuxNs699 Ω F] (hC : AuxNs340) (hO : derivationRingHomAlgHomDef_2) (hg : 2 ≤ aux_sym_2928 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * aux_sym_2928 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, aux_sym_9993 d → Flat F d → d = 0)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[ℂ] Ω, aux_sym_57 F σ → σ c = c) : c ∈ aux_sym_3255 Ω F := by
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  have h_step_15621 : e.range = i.range := SetLike.coe_injective (by simpa [AlgHom.coe_range] using hr.symm)
  let σ : Ω ≃ₐ[ℂ] Ω := (AlgEquiv.ofInjectiveField e).trans
    ((Subalgebra.equivOfEq _ _ h_step_15621).trans (AlgEquiv.ofInjectiveField i).symm)
  have key : ∀ y, i (σ y) = e y := by
    intro y
    have h1 : ∀ z : i.range, i ((AlgEquiv.ofInjectiveField i).symm z) = z := fun z => by
      conv_rhs => rw [← (AlgEquiv.ofInjectiveField i).apply_symm_apply z]
      rfl
    exact h1 _
  have aux_sym_9549 : AuxNs5990 (i.toRingHom.comp σ.toRingEquiv.toRingHom) j' := by
    have : i.toRingHom.comp σ.toRingEquiv.toRingHom = e.toRingHom := RingHom.ext key
    rw [this]
    exact he
  have hl : aux_sym_57 F σ := hC Ω F Ω' F' i.toRingHom j hi hg σ.toRingEquiv j' aux_sym_9549
  rw [← key c, hc σ hl]

theorem of_intermediate_field_alg_hom_lem_15 (M : IntermediateField ℂ Ω) (x : Ω) (hfin : (algHomComplexDef_24 F x).Finite)
    (hM : ∀ c, (∀ σ : Ω ≃ₐ[ℂ] Ω, aux_sym_57 F σ → σ c = c) → c ∈ M) : IsAlgebraic M x := by
  classical
  set s := hfin.toFinset with hs
  have hp : ∀ σ : Ω ≃ₐ[ℂ] Ω, aux_sym_57 F σ →
      (∏ y ∈ s, (X - C y)).map (σ : Ω →+* Ω) = ∏ y ∈ s, (X - C y) := by
    intro σ hσ
    have h_step_5657 : s.image σ = s := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · simp only [Finset.mem_image, hs, Set.Finite.mem_toFinset] at hz ⊢
        obtain ⟨y, ⟨τ, hτ, rfl⟩, rfl⟩ := hz
        exact ⟨σ * τ, of_alg_hom_complex_lem_7 hσ hτ, rfl⟩
      · rw [Finset.card_image_of_injective _ σ.injective]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe]
    conv_rhs => rw [← h_step_5657]
    rw [Finset.prod_image fun a _ b _ h => σ.injective h]
  have hcoeff : ∀ n, (∏ y ∈ s, (X - C y)).coeff n ∈ M := fun n => hM _ fun σ hσ => by
    simpa [coeff_map] using congrArg (coeff · n) (hp σ hσ)
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap M Ω) _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩)
  have h_step_16576 : (∏ y ∈ s, (X - C y)).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hxs : x ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    exact ⟨1, alg_hom_complex_lem_8, rfl⟩
  refine ⟨q, fun h0 => h_step_16576.ne_zero ?_, ?_⟩
  · rw [← hq, h0, Polynomial.map_zero]
  · rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero hxs (by simp)

end IntermediateFieldDerivationNs8

open IntermediateFieldDerivationNs8 in
theorem aux_lem_15330 : auxDef_2510 := by
  intro hC h_step_20974 hO hU g hg
  obtain ⟨Ω, F, _, _, _, _, _, hgen, hdim, aux_sym_10493⟩ := h_step_20974 g hg
  have hg2 : 2 ≤ aux_sym_2928 Ω F := hgen ▸ hg
  have hd : Algebra.trdeg ℂ Ω = (3 * aux_sym_2928 Ω F - 3 : ℕ) := by rw [hgen]; exact hdim
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, hgen, hdim, ⟨fun x => ?_⟩⟩⟩
  exact of_intermediate_field_alg_hom_lem_15 _ x (of_derivation_complex_lem_3 hU hO hg2 hd aux_sym_10493 x)
    fun c hc => mem_of_derivation_alg_hom_lem_7 hC hO hg2 hd aux_sym_10493 c hc

end aux_sym_5167.AuxNs6291.AuxNs4657
