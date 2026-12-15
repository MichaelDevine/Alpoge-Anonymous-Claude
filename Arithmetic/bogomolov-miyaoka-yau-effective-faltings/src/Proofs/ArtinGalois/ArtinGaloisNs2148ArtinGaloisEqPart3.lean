import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

namespace ArtinGaloisNs456

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem artin_galois_eq_lem_2772 {σ τ : Ω ≃ₐ[ℂ] Ω} (hσ : ConvexMeasureNs16 F σ) (hτ : ConvexMeasureNs16 F τ) : ConvexMeasureNs16 F ⇑(σ * τ) := by
  obtain ⟨a, ha⟩ := hσ
  obtain ⟨b, hb⟩ := hτ
  exact ⟨b.trans a, fun c => by simp [ha, hb]⟩

theorem artin_galois_eq_lem_3540 : ConvexMeasureNs16 F ⇑(1 : Ω ≃ₐ[ℂ] Ω) := ⟨RingEquiv.refl F, fun c => by simp⟩

variable (F) in
def IsAbsExistsPred376 (x : Ω) : Set Ω := {y | ∃ σ : Ω ≃ₐ[ℂ] Ω, ConvexMeasureNs16 F σ ∧ σ x = y}

theorem artin_galois_finite_lem_64 [MatrixLinearNs232 Ω F] (hU : CoreArithmeticNs188) (hO : PolynomialRingsStruct40) (hg : 2 ≤ genus Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * genus Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, PolynomialRingsChainNs4 d → Flat F d → d = 0)
    (x : Ω) : (IsAbsExistsPred376 F x).Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  have hσ : ∀ n, ∃ σ : Ω ≃ₐ[ℂ] Ω, ConvexMeasureNs16 F σ ∧ σ x = f n := fun n => (f n).2
  choose σ hl hx using hσ
  obtain ⟨Ω', F', _, _, _, _, _, i, e, j, j', hi, he, H⟩ := hU Ω F hg σ hl
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  obtain ⟨μ, hμ⟩ : e x ∈ Set.range i := hr ▸ Set.mem_range_self x
  refine H x μ hμ.symm (Set.Subsingleton.finite fun m hm n hn => f.injective (Subtype.ext ?_))
  rw [← hx m, ← hx n]
  exact hm.trans hn.symm

theorem artin_galois_mem_lem_1158 [MatrixLinearNs232 Ω F] (hC : WittSubspaceNs54) (hO : PolynomialRingsStruct40) (hg : 2 ≤ genus Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * genus Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, PolynomialRingsChainNs4 d → Flat F d → d = 0)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[ℂ] Ω, ConvexMeasureNs16 F σ → σ c = c) : c ∈ absDef_170 Ω F := by
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  have h_eq_hyp_2712 : e.range = i.range := SetLike.coe_injective (by simpa [AlgHom.coe_range] using hr.symm)
  let σ : Ω ≃ₐ[ℂ] Ω := (AlgEquiv.ofInjectiveField e).trans
    ((Subalgebra.equivOfEq _ _ h_eq_hyp_2712).trans (AlgEquiv.ofInjectiveField i).symm)
  have key : ∀ y, i (σ y) = e y := by
    intro y
    have h1 : ∀ z : i.range, i ((AlgEquiv.ofInjectiveField i).symm z) = z := fun z => by
      conv_rhs => rw [← (AlgEquiv.ofInjectiveField i).apply_symm_apply z]
      rfl
    exact h1 _
  have schemes_curves_eq_lem_3492 : MatrixLinearNs2546 (i.toRingHom.comp σ.toRingEquiv.toRingHom) j' := by
    have : i.toRingHom.comp σ.toRingEquiv.toRingHom = e.toRingHom := RingHom.ext key
    rw [this]
    exact he
  have hl : ConvexMeasureNs16 F σ := hC Ω F Ω' F' i.toRingHom j hi hg σ.toRingEquiv j' schemes_curves_eq_lem_3492
  rw [← key c, hc σ hl]

theorem artin_galois_prop_lem_2332 (M : IntermediateField ℂ Ω) (x : Ω) (hfin : (IsAbsExistsPred376 F x).Finite)
    (hM : ∀ c, (∀ σ : Ω ≃ₐ[ℂ] Ω, ConvexMeasureNs16 F σ → σ c = c) → c ∈ M) : IsAlgebraic M x := by
  classical
  set s := hfin.toFinset with hs
  have hp : ∀ σ : Ω ≃ₐ[ℂ] Ω, ConvexMeasureNs16 F σ →
      (∏ y ∈ s, (X - C y)).map (σ : Ω →+* Ω) = ∏ y ∈ s, (X - C y) := by
    intro σ hσ
    have h_step_hyp_6472 : s.image σ = s := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · simp only [Finset.mem_image, hs, Set.Finite.mem_toFinset] at hz ⊢
        obtain ⟨y, ⟨τ, hτ, rfl⟩, rfl⟩ := hz
        exact ⟨σ * τ, artin_galois_eq_lem_2772 hσ hτ, rfl⟩
      · rw [Finset.card_image_of_injective _ σ.injective]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe]
    conv_rhs => rw [← h_step_hyp_6472]
    rw [Finset.prod_image fun a _ b _ h => σ.injective h]
  have hcoeff : ∀ n, (∏ y ∈ s, (X - C y)).coeff n ∈ M := fun n => hM _ fun σ hσ => by
    simpa [coeff_map] using congrArg (coeff · n) (hp σ hσ)
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap M Ω) _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩)
  have h_step_hyp_18768 : (∏ y ∈ s, (X - C y)).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hxs : x ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    exact ⟨1, artin_galois_eq_lem_3540, rfl⟩
  refine ⟨q, fun h0 => h_step_hyp_18768.ne_zero ?_, ?_⟩
  · rw [← hq, h0, Polynomial.map_zero]
  · rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero hxs (by simp)

end ArtinGaloisNs456

open ArtinGaloisNs456 in
theorem artin_galois_eq_lem_4718 : IsPolynomialRingsEqPred230 := by
  intro hC h_ideal_norm_ideal_hyp_2 hO hU g hg
  obtain ⟨Ω, F, _, _, _, _, _, hgen, hdim, matrix_linear_exists_of_mvpoly_poly_lem_80⟩ := h_ideal_norm_ideal_hyp_2 g hg
  have hg2 : 2 ≤ genus Ω F := hgen ▸ hg
  have hd : Algebra.trdeg ℂ Ω = (3 * genus Ω F - 3 : ℕ) := by rw [hgen]; exact hdim
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, hgen, hdim, ⟨fun x => ?_⟩⟩⟩
  exact artin_galois_prop_lem_2332 _ x (artin_galois_finite_lem_64 hU hO hg2 hd matrix_linear_exists_of_mvpoly_poly_lem_80 x)
    fun c hc => artin_galois_mem_lem_1158 hC hO hg2 hd matrix_linear_exists_of_mvpoly_poly_lem_80 c hc

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
