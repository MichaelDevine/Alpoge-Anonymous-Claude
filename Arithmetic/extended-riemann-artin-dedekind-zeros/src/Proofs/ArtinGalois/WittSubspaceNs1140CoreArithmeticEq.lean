module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2070
public import Proofs.ComplexAnalytic.WittSubspaceNs1140AnalyticOrderNe
public import Proofs.ArtinGalois.CoreArithmeticNs70PrimeSpectrumIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem core_arithmetic_eq_zero_of_coeff_lem (hR : InfPlaceGaloisIdealStruct) (hMI : CardSumStruct12) (D : ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef M)) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_eq_hyp_8116 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ coreArithmeticDef_2070 ψ * Complex.exp (repSumDef (artinGaloisDef_1276 H ψ) s))
    (γ : ℝ) :
    (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, D.matrixLinearDef_20 γ g * artinGaloisDef_1276 H ψ g := by
  classical
  obtain ⟨E, h_tot_deg_le_hyp_34, h_step_hyp_4904, -, -, h_zmod_eq_hyp_14⟩ := CoreArithmeticNs70.deriv_sum_lt_of_diff_norm_lem hR H ψ
  have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h_eq_hyp_8354 : ∑ g, artinGaloisDef_1276 H ψ g = (Fintype.card Gal(M/ℚ) : ℂ) * (coreArithmeticDef_2070 ψ : ℂ) := by
    have h := hMI Gal(M/ℚ) H ψ
    rw [Nat.card_eq_fintype_card] at h
    have he : (coreArithmeticDef_2070 ψ : ℂ) = (Fintype.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, artinGaloisDef_1276 H ψ g := by
      rw [h]
      by_cases hψ : ψ = 1 <;> simp [coreArithmeticDef_2070, hψ]
    rw [he, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set b : D.idx → ℂ := fun k => ∑ σ, artinGaloisDef_1276 H ψ σ * D.coef σ k with hb
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ (n : ℕ) (u X L' : ℂ), u ≠ 0 → X ≠ 0 →
      ((n : ℂ) * u ^ (n - 1) * 1 * X + u ^ n * (X * L')) / (u ^ n * X) = n / u + L' := by
    intro n u X L' hu hX
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_div]
      field_simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have h_mem_hyp_926 : ∀ s : ℂ, 1 < s.re →
      F s ≠ 0 ∧ deriv F s / F s = (coreArithmeticDef_2070 ψ : ℂ) / (s - 1) + deriv (repSumDef (artinGaloisDef_1276 H ψ)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hL := CoreArithmeticNs70.prime_spectrum_ideal_norm_ideal_prop_lem (artinGaloisDef_1276 H ψ) hs
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : F =ᶠ[nhds s] fun t => (t - 1) ^ coreArithmeticDef_2070 ψ * Complex.exp (repSumDef (artinGaloisDef_1276 H ψ) t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun t ht => h_eq_hyp_8116 t ht)
    have h1 : HasDerivAt (fun t : ℂ => (t - 1) ^ coreArithmeticDef_2070 ψ)
        ((coreArithmeticDef_2070 ψ : ℂ) * (s - 1) ^ (coreArithmeticDef_2070 ψ - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).pow (coreArithmeticDef_2070 ψ)
    have hG : HasDerivAt (fun t => (t - 1) ^ coreArithmeticDef_2070 ψ * Complex.exp (repSumDef (artinGaloisDef_1276 H ψ) t)) _ s :=
      h1.mul hL.differentiableAt.hasDerivAt.cexp
    have hX : Complex.exp (repSumDef (artinGaloisDef_1276 H ψ) s) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [h_eq_hyp_8116 s hs]
      exact mul_ne_zero (pow_ne_zero _ hs1) hX
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq, hG.deriv, h_eq_hyp_8116 s hs]
      exact key _ _ _ _ hs1 hX
  have hFE : ∀ s : ℂ, 1 < s.re → deriv (F * E) s / (F * E) s =
      ∑ k, b k * (deriv (D.fn k) s / D.fn k s) + (fun _ => (0 : ℂ)) s := by
    intro s hs
    obtain ⟨hF0, h_diff_hyp_104⟩ := h_mem_hyp_926 s hs
    have h_ne_zero_hyp_1642 : E s ≠ 0 := h_step_hyp_4904 s (by linarith)
    have hsplit : deriv (F * E) s / (F * E) s = deriv F s / F s + deriv E s / E s := by
      rw [deriv_mul (hF s) (h_tot_deg_le_hyp_34 s), Pi.mul_apply]
      field_simp
    have hD : ∀ σ, sumGaloisDef σ s = 1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
      fun σ => (D.core_arithmetic_eq_lem_24118 σ s hs).tsum_eq
    have hsum := h_zmod_eq_hyp_14 s hs
    simp only [hD] at hsum
    have h1 : ∑ σ, artinGaloisDef_1276 H ψ σ * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s)) =
        (∑ σ, artinGaloisDef_1276 H ψ σ) * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) -
          ∑ k, b k * (deriv (D.fn k) s / D.fn k s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, hb]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hc : ((Fintype.card Gal(M/ℚ) : ℂ) * (coreArithmeticDef_2070 ψ : ℂ)) *
        (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) = (coreArithmeticDef_2070 ψ : ℂ) / (s - 1) := by
      field_simp
    rw [h1, h_eq_hyp_8354, hc] at hsum
    rw [hsplit, h_diff_hyp_104]
    linear_combination hsum
  have hz : (0 : ℝ) < (1 / 2 + γ * Complex.I : ℂ).re := by simp
  have h_step_hyp_30152 := analytic_order_sum_eq_of_diff_on_diff_lem (F * E) D.fn b (fun _ => 0) (hF.mul h_tot_deg_le_hyp_34) D.poly_nat_deg_le_of_diff_norm_lem
    (differentiableOn_const 0)
    (fun s hs => mul_ne_zero (h_mem_hyp_926 s hs).1 (h_step_hyp_4904 s (by linarith)))
    (fun k s hs => D.prop_fld_1352 k s (by linarith)) hFE _ hz
  have h_mem_hyp_2988 : AnalyticAt ℂ E (1 / 2 + γ * Complex.I) := h_tot_deg_le_hyp_34.analyticAt _
  have hFa : AnalyticAt ℂ F (1 / 2 + γ * Complex.I) := hF.analyticAt _
  have hmul : analyticOrderNatAt (F * E) (1 / 2 + γ * Complex.I) =
      analyticOrderNatAt F (1 / 2 + γ * Complex.I) := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul hFa h_mem_hyp_2988,
      h_mem_hyp_2988.analyticOrderAt_eq_zero.mpr (h_step_hyp_4904 _ hz), add_zero]
  rw [← hmul, h_step_hyp_30152]
  simp only [hb, ConvexMeasureNs50.matrixLinearDef_20, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

end ArtinDedekindLSeries.WittSubspaceNs1140
