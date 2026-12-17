module

public import Proofs.NumberField.NumberFieldComplexSum
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq21
public import Proofs.Galois.GaloisIntermediateFieldNumberField48
public import Proofs.Galois.GaloisNumberFieldPlaceLe11
public import Proofs.Galois.GaloisNumberFieldIdealEq10
public import Proofs.Galois.GaloisNumberFieldPlaceIff3
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace aux_sym_10207.AuxNs6470

open NumberField NumberField.InfinitePlace Complex IntermediateField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem complex_lt_of_deriv_lem_4 {Ξ R : ℂ → ℂ} (h_step_53136 : Differentiable ℂ Ξ)
    (hR : DifferentiableOn ℂ R {s : ℂ | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → Ξ s = R s) :
    ∀ s : ℂ, 0 < s.re → Ξ s = R s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := h_step_53136.differentiableOn.analyticOnNhd hU
  have hB := hR.analyticOnNhd hU
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have h2 : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have aux_sym_398 : Ξ =ᶠ[nhds (2:ℂ)] R := by
    filter_upwards [hO.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs using h s hs
  intro s hs
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv h2 aux_sym_398 hs

theorem complex_deriv_lt_lem_13 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (e a b : ℕ) :
    DifferentiableOn ℂ (fun s => s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
      {s : ℂ | 0 < s.re} := by
  have hG : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := by
    intro z hz
    have h : DifferentiableAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z :=
      (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    simpa only [inv_inv] using h
  intro s hs
  have hs' : 0 < s.re := hs
  have h1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have aux_sym_4939 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s :=
    (hG _ h1).comp s (differentiableAt_id.add_const 1)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_id.pow e).mul ((hG s hs').pow a)).mul (aux_sym_4939.pow b)).mul (hF s)

theorem complex_deriv_lt_of_ring_hom_lem (hH : numberFieldComplexDerivDef_4) (hR : galoisNumberFieldPlaceDef) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_step_46593 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ complexDef_449 ψ * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ a b : ℕ, (a : ℂ) = (subgroupComplexDef_12 H ψ 1 + subgroupComplexDef_12 H ψ τ) / 2 ∧
      (b : ℂ) = (subgroupComplexDef_12 H ψ 1 - subgroupComplexDef_12 H ψ τ) / 2 ∧
      ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 0 < s.re →
        Ξ s = s ^ complexDef_449 ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s := by
  classical
  obtain ⟨c, h_step_54585, hcR⟩ := hR (fixedField H) M (AuxNs135.AuxNs2701.subgroupComplexDef_13 H ψ)
  have hind : subgroupComplexDef_12 H ψ =
      subgroupComplexDef_12 (algHomSubgroupDef_2 (fixedField H) M) (complexDef_590 (AuxNs135.AuxNs2701.subgroupComplexDef_13 H ψ)) := by
    rw [AuxNs135.AuxNs2701.complex_eq_of_subgroup_lem]
    rfl
  obtain ⟨ha, hb⟩ := AuxNs135.complex_card_of_number_field_lem (AuxNs135.AuxNs2701.subgroupComplexDef_13 H ψ) c hcR φ τ hτ
  refine ⟨nrRealPlaces (fixedField H) - c.aux_sym_4017.card + nrComplexPlaces (fixedField H),
    c.aux_sym_4017.card + nrComplexPlaces (fixedField H), by rw [hind]; exact ha,
    by rw [hind]; exact hb, ?_⟩
  have aux_sym_2575 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ complexDef_449 ψ * c.complexCoeffDef s := by
    intro s hs
    rw [h_step_46593 s hs, AuxNs135.AuxNs2701.complex_eq_of_subgroup_lem,
      AuxNs135.eq_of_galois_complex_lem (K := fixedField H) (fun g => (AuxNs135.AuxNs2701.subgroupComplexDef_13 H ψ g : ℂ)) hs,
      AuxNs135.complex_exp_eq_of_galois_lem_2 (AuxNs135.AuxNs2701.subgroupComplexDef_13 H ψ) c h_step_54585 hs]
  have hG : ∀ s : ℂ, c.aux_sym_146 s =
      Gammaℝ s ^ (nrRealPlaces (fixedField H) - c.aux_sym_4017.card + nrComplexPlaces (fixedField H)) *
        Gammaℝ (s + 1) ^ (c.aux_sym_4017.card + nrComplexPlaces (fixedField H)) := by
    intro s
    unfold aux_sym_851.aux_sym_146
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
    ring
  obtain ⟨⟨ξ, h_step_6483, h_step_50772, h_step_12211⟩, -⟩ := hH (fixedField H) c
  refine ⟨if ψ = 1 then ξ else dslope (dslope ξ 0) 1, ?_, ?_⟩
  · split_ifs
    · exact h_step_6483
    · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
        Filter.univ_mem).mpr h_step_6483.differentiableOn
      have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
        Filter.univ_mem).mpr h0
      exact differentiableOn_univ.mp h1
  · refine complex_lt_of_deriv_lem_4 ?_ (complex_deriv_lt_lem_13 F hF _ _ _) ?_
    · split_ifs
      · exact h_step_6483
      · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
          Filter.univ_mem).mpr h_step_6483.differentiableOn
        have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
          Filter.univ_mem).mpr h0
        exact differentiableOn_univ.mp h1
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs; linarith
    have h_step_28023 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hψ : ψ = 1
    · have he : complexDef_449 ψ = 1 := by simp [complexDef_449, hψ]
      rw [if_pos hψ, h_step_50772 s hs, aux_sym_2575 s hs, hG s, he]
      ring
    · have he : complexDef_449 ψ = 0 := by simp [complexDef_449, hψ]
      have hψ' : AuxNs135.AuxNs2701.subgroupComplexDef_13 H ψ ≠ 1 := by
        intro h'
        apply hψ
        refine MonoidHom.ext fun x => ?_
        have := DFunLike.congr_fun h' ((AuxNs135.AuxNs2701.subgroupDef_30 H).symm x)
        simpa [AuxNs135.AuxNs2701.subgroupComplexDef_13] using this
      have hP : ¬ c.aux_sym_72 := fun   hP => hψ' (eq_of_galois_number_field_lem_2 _ c h_step_54585 hP)
      obtain ⟨h_step_28908, h_step_13912⟩ := h_step_12211 hP
      rw [if_neg hψ, dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ one_ne_zero,
        slope_def_field, slope_def_field, h_step_28908, h_step_13912, h_step_50772 s hs, aux_sym_2575 s hs, hG s, he]
      field_simp
      ring

end aux_sym_10207.AuxNs6470
