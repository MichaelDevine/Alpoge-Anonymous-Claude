module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open AbcStatement

namespace CoreArithmeticNs1108

private theorem core_arithmetic_ne_zero_lem_472 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem core_arithmetic_ne_zero_lem_710 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private theorem core_arithmetic_eq_lem_15296 (Λ : PeriodPair) (p : ℕ) [NeZero p] (a ζ : ℂ) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, a] : Fin 2 → ℂ) =
      zmodDef_362 Λ p (p * ζ / Λ.ω₁) (p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁) := by
  have h₁ := core_arithmetic_ne_zero_lem_472 Λ
  have h₂ := core_arithmetic_ne_zero_lem_710 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  funext i
  fin_cases i <;> simp [zmodDef_362] <;> field_simp

private theorem norm_le_lem_1074 (Λ : PeriodPair) (p a : ℕ) (r : ℝ) (ζ : ℂ) (h_step_hyp_26672 : ArtinGaloisNs2306 Λ)
    (h : p * (a + 1) * ‖ζ‖ ≤ r * ‖Λ.ω₁‖) :
    ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
      ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
  have h₁ : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (core_arithmetic_ne_zero_lem_472 Λ)
  have h₂ : ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ := h_step_hyp_26672.1
  have hz := norm_nonneg ζ
  have hA : ‖(p : ℂ) * ζ / Λ.ω₁‖ = p * ‖ζ‖ / ‖Λ.ω₁‖ := by simp
  have hB : ‖(p : ℂ) * a * ζ / Λ.ω₂‖ = p * a * ‖ζ‖ / ‖Λ.ω₂‖ := by simp
  have hB' : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₂‖ ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ :=
    div_le_div_of_nonneg_left (by positivity) h₁ h₂
  have hsum : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₁‖ + p * ‖ζ‖ / ‖Λ.ω₁‖ ≤ r := by
    rw [← add_div, div_le_iff₀ h₁]; nlinarith
  have hpa : (0 : ℝ) ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  have hp1 : (0 : ℝ) ≤ p * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  refine ⟨by rw [hA]; linarith, by rw [hB]; linarith, ?_⟩
  calc _ ≤ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ + ‖(p : ℂ) * ζ / Λ.ω₁‖ := norm_sub_le _ _
    _ ≤ r := by rw [hA, hB]; linarith

end CoreArithmeticNs1108

open CoreArithmeticNs1108 in
theorem core_arithmetic_eq_lem_22232 : CoreArithmeticNs1108 := by
  intro hAn h_step_hyp_12358 h_mem_hyp_3354 p _ Λ c S S' Φ a k n r R E σ hp h_step_hyp_26672 hn hR hσ hrn h_step_hyp_51420 h_eq_hyp_7056 hS hΦ coreArithmeticDef_2274
  set F : ℂ → ℂ := fun ζ => matrixSumMatrixDef_6 Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)])
    with hF
  have h_step_hyp_47216 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
        ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    refine norm_le_lem_1074 Λ p a r ζ h_step_hyp_26672 (le_trans ?_ h_eq_hyp_7056)
    gcongr
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 R) := by
    intro ζ hζ
    obtain ⟨ht, hu, -⟩ := h_step_hyp_47216 ζ hζ
    have h_step_hyp_59630 : ∀ (i : Fin 2) (b : Fin 2 → ZMod p),
        (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ) i + polynomialRingsDef_88 Λ b ∉
          Λ.lattice := by
      intro i b
      rw [core_arithmetic_eq_lem_15296 Λ p]
      fin_cases i
      · simpa [zmodDef_362] using h_step_hyp_12358 p Λ 0 _ b hp h_step_hyp_26672 (ht.trans h_step_hyp_51420)
      · simpa [zmodDef_362] using h_step_hyp_12358 p Λ 1 _ b hp h_step_hyp_26672 (hu.trans h_step_hyp_51420)
    have hg : DifferentiableAt ℂ
        (fun ζ : ℂ => (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ)) ζ :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const _)
    exact ((hAn p Λ c _ h_step_hyp_59630).differentiableAt.comp ζ hg).differentiableWithinAt
  have hbound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖F ζ‖ ≤ E / σ ^ 2 := by
    intro ζ hζ
    obtain ⟨ht, hu, hs⟩ := h_step_hyp_47216 ζ hζ
    set t : ℂ := p * ζ / Λ.ω₁
    set s : ℂ := p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁
    have primeSpectrumIdealPrimeDef : t + s = p * a * ζ / Λ.ω₂ := by ring
    have matrix_linear_mem_lem_1702 : ‖t‖ ≤ r := ht
    have h_norm_le_hyp_26 : ‖t + s‖ ≤ r := by rw [primeSpectrumIdealPrimeDef]; exact hu
    have core_arithmetic_eq_of_has_deriv_lem : |t.im| ≤ 1 / n := (Complex.abs_im_le_norm t).trans (matrix_linear_mem_lem_1702.trans hrn)
    have zmodDef_48 : Φ t s = S t * S' (t + s) * F ζ := by
      rw [coreArithmeticDef_2274 t s (matrix_linear_mem_lem_1702.trans h_step_hyp_51420) (h_norm_le_hyp_26.trans h_step_hyp_51420), hF]
      simp only
      rw [core_arithmetic_eq_lem_15296 Λ p]
    have hE := hΦ t s core_arithmetic_eq_of_has_deriv_lem hs
    obtain ⟨hS₁, -⟩ := hS t matrix_linear_mem_lem_1702
    obtain ⟨-, hS₂⟩ := hS (t + s) h_norm_le_hyp_26
    rw [zmodDef_48, norm_mul, norm_mul] at hE
    rw [le_div_iff₀ (by positivity)]
    have hF0 := norm_nonneg (F ζ)
    calc ‖F ζ‖ * σ ^ 2 = σ * σ * ‖F ζ‖ := by ring
      _ ≤ ‖S t‖ * ‖S' (t + s)‖ * ‖F ζ‖ := by gcongr
      _ ≤ E := hE
  have hC := h_mem_hyp_3354 F R (E / σ ^ 2) k hR hdiff hbound
  show ‖iteratedDeriv k F 0‖ ≤ _
  calc _ ≤ _ := hC
    _ = k.factorial * E / (σ ^ 2 * R ^ k) := by ring

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
