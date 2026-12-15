module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2070
public import Proofs.ArtinGalois.ArtinGaloisNs2276ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1190ArtinGalois648
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealNormIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisEqPart2
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisEq
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField NumberField.InfinitePlace Complex IntermediateField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem artin_galois_lt_of_diff_on_diff_lem {Ξ R : ℂ → ℂ} (h_step_hyp_60028 : Differentiable ℂ Ξ)
    (hR : DifferentiableOn ℂ R {s : ℂ | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → Ξ s = R s) :
    ∀ s : ℂ, 0 < s.re → Ξ s = R s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := h_step_hyp_60028.differentiableOn.analyticOnNhd hU
  have hB := hR.analyticOnNhd hU
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have h2 : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Ξ =ᶠ[nhds (2:ℂ)] R := by
    filter_upwards [hO.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs using h s hs
  intro s hs
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv h2 matrix_linear_eq_of_mvpoly_poly_lem_12 hs

theorem diff_on_diff_abs_lt_lem_8 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (e a b : ℕ) :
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
  have val_fld_2938 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s :=
    (hG _ h1).comp s (differentiableAt_id.add_const 1)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_id.pow e).mul ((hG s hs').pow a)).mul (val_fld_2938.pow b)).mul (hF s)

theorem artin_galois_lt_of_diff_lem (hH : DiffNormStruct) (hR : InfPlaceGaloisIdealStruct) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_eq_hyp_8116 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ coreArithmeticDef_2070 ψ * Complex.exp (repSumDef (artinGaloisDef_1276 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ a b : ℕ, (a : ℂ) = (artinGaloisDef_1276 H ψ 1 + artinGaloisDef_1276 H ψ τ) / 2 ∧
      (b : ℂ) = (artinGaloisDef_1276 H ψ 1 - artinGaloisDef_1276 H ψ τ) / 2 ∧
      ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 0 < s.re →
        Ξ s = s ^ coreArithmeticDef_2070 ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s := by
  classical
  obtain ⟨c, h_step_hyp_61688, hcR⟩ := hR (fixedField H) M (CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_1294 H ψ)
  have hind : artinGaloisDef_1276 H ψ =
      artinGaloisDef_1276 (artinGaloisDef_436 (fixedField H) M) (galoisDef_6 (CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_1294 H ψ)) := by
    rw [CoreArithmeticNs70.ArtinGaloisNs1190.artin_galois_eq_lem_906]
    rfl
  obtain ⟨ha, hb⟩ := CoreArithmeticNs70.card_eq_lem_154 (CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_1294 H ψ) c hcR φ τ hτ
  refine ⟨nrRealPlaces (fixedField H) - c.inf_place_fld.card + nrComplexPlaces (fixedField H),
    c.inf_place_fld.card + nrComplexPlaces (fixedField H), by rw [hind]; exact ha,
    by rw [hind]; exact hb, ?_⟩
  have prop_fld_480 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ coreArithmeticDef_2070 ψ * c.lseriesCoeffDef s := by
    intro s hs
    rw [h_eq_hyp_8116 s hs, CoreArithmeticNs70.ArtinGaloisNs1190.artin_galois_eq_lem_906,
      CoreArithmeticNs70.artin_galois_prop_of_galois_lem_28 (K := fixedField H) (fun g => (CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_1294 H ψ g : ℂ)) hs,
      CoreArithmeticNs70.artin_galois_eq_of_galois_lem_28 (CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_1294 H ψ) c h_step_hyp_61688 hs]
  have hG : ∀ s : ℂ, c.cardDef_4 s =
      Gammaℝ s ^ (nrRealPlaces (fixedField H) - c.inf_place_fld.card + nrComplexPlaces (fixedField H)) *
        Gammaℝ (s + 1) ^ (c.inf_place_fld.card + nrComplexPlaces (fixedField H)) := by
    intro s
    unfold ZetaLSeriesNs6.cardDef_4
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
    ring
  obtain ⟨⟨ξ, h_diff_hyp_14, h_step_hyp_57360, h_ne_zero_hyp_416⟩, -⟩ := hH (fixedField H) c
  refine ⟨if ψ = 1 then ξ else dslope (dslope ξ 0) 1, ?_, ?_⟩
  · split_ifs
    · exact h_diff_hyp_14
    · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
        Filter.univ_mem).mpr h_diff_hyp_14.differentiableOn
      have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
        Filter.univ_mem).mpr h0
      exact differentiableOn_univ.mp h1
  · refine artin_galois_lt_of_diff_on_diff_lem ?_ (diff_on_diff_abs_lt_lem_8 F hF _ _ _) ?_
    · split_ifs
      · exact h_diff_hyp_14
      · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
          Filter.univ_mem).mpr h_diff_hyp_14.differentiableOn
        have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
          Filter.univ_mem).mpr h0
        exact differentiableOn_univ.mp h1
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs; linarith
    have h_ne_zero_hyp_1010 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hψ : ψ = 1
    · have he : coreArithmeticDef_2070 ψ = 1 := by simp [coreArithmeticDef_2070, hψ]
      rw [if_pos hψ, h_step_hyp_57360 s hs, prop_fld_480 s hs, hG s, he]
      ring
    · have he : coreArithmeticDef_2070 ψ = 0 := by simp [coreArithmeticDef_2070, hψ]
      have hψ' : CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_1294 H ψ ≠ 1 := by
        intro h'
        apply hψ
        refine MonoidHom.ext fun x => ?_
        have := DFunLike.congr_fun h' ((CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_648 H).symm x)
        simpa [CoreArithmeticNs70.ArtinGaloisNs1190.artinGaloisDef_1294] using this
      have hP : ¬ c.IdealSuppSchemeStruct := fun   hP => hψ' (artin_galois_eq_of_galois_lem_4 _ c h_step_hyp_61688 hP)
      obtain ⟨h_eq_hyp_4992, h_step_hyp_15760⟩ := h_ne_zero_hyp_416 hP
      rw [if_neg hψ, dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ one_ne_zero,
        slope_def_field, slope_def_field, h_eq_hyp_4992, h_step_hyp_15760, h_step_hyp_57360 s hs, prop_fld_480 s hs, hG s, he]
      field_simp
      ring

end ArtinDedekindLSeries.WittSubspaceNs1140
