import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

namespace Arithmetic2.MilnorWood.Cone

open Set

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma core_arithmetic_exists_lem_340 (hs : IsMvpolyPolyDerivNeZeroPred) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    (hc : IsPreconnected U.Ω) {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g)
    (core_arithmetic_eq_zero_lem_46 : ∃ x ∈ U.Ω, f x ≠ 0) (hg0 : ∃ x ∈ U.Ω, g x ≠ 0) :
    ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, coreArithmeticDef_2274, -⟩ := hs n X U hU
  obtain ⟨x, hx, hgx⟩ := hg0
  obtain ⟨V, hV, h_step_hyp_53082⟩ := continuousOn_iff'.1 (hcont g hg) {0}ᶜ isOpen_compl_singleton
  have hxV : x ∈ V := ((h_step_hyp_53082 ▸ (⟨hgx, hx⟩ : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω)) : x ∈ V ∩ U.Ω).1
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 ((coreArithmeticDef_2274 hc f hf core_arithmetic_eq_zero_lem_46).1 hx) V hV hxV
  have hyg : y ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := h_step_hyp_53082 ▸ ⟨hyV, hy.1⟩
  exact ⟨y, hy.1, hy.2, hyg.1⟩

private lemma schemes_curves_prop_of_matrix_lem_10 {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 (f * g) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private lemma core_arithmetic_eq_lem_24576 {U : MatrixLinearNs626 X n} {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (m : ℕ) : U.ComplexAnalyticNs154 (f ^ m) :=
  fun O σ h => (hf O σ h).pow m

theorem core_arithmetic_eq_lem_23948 : IsCoreArithmeticEqPred2790 := by
  intro G n e a b X _ U φ φ' B hU hφ hφ' hB hE
  obtain ⟨C₀, hC₀⟩ := hB
  set q : ℕ := (a + b + 1) * e + 1 with hq
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, ⟨h_step_hyp_59470, h_step_hyp_58382, C₁, hC₁⟩, val_fld_1588⟩ := hφ (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, ⟨h_step_hyp_3168, h_step_hyp_18842, C₂, hC₂⟩, val_fld_186⟩ := hφ' (1 / q) (by positivity)
  obtain ⟨k₃, hk₃, h₃, ⟨h_step_hyp_50894, h_step_hyp_35302, C₃, h_lt_hyp_1176⟩, h_step_hyp_52502⟩ := hE
  set p₁ := a * k₂ * k₃ * q
  set p₂ := b * k₁ * k₃ * q
  set p₃ := k₁ * k₂ * (a + b + 1)
  have hp₃ : p₃ ≠ 0 := by positivity
  have hnz : ∀ {f : X → ℂ}, U.ComplexAnalyticNs154 f → (∀ x ∉ U.Ω, f x = 0) → f ≠ 0 → ∃ x ∈ U.Ω, f x ≠ 0 := by
    intro f _ hoff coeff_ne_zero_of_val_lem
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact coeff_ne_zero_of_val_lem (funext fun x => by by_cases hx : x ∈ U.Ω <;> simp [hcon, hoff, hx])
  have h_eq_hyp_6080 := hnz h_step_hyp_59470 h_step_hyp_58382 val_fld_1588
  have h_eq_hyp_9002 := hnz h_step_hyp_3168 h_step_hyp_18842 val_fld_186
  have h_eq_hyp_1242 := hnz h_step_hyp_50894 h_step_hyp_35302 h_step_hyp_52502
  have hc := hU.2.isPreconnected
  obtain ⟨x₁, hx₁, h₁x, h₂x⟩ := core_arithmetic_exists_lem_340 G.witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem hU.1 hc h_step_hyp_59470 h_step_hyp_3168 h_eq_hyp_6080 h_eq_hyp_9002
  obtain ⟨x, hx, h_step_hyp_28288, h₃x⟩ := core_arithmetic_exists_lem_340 G.witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem hU.1 hc
    (schemes_curves_prop_of_matrix_lem_10 (core_arithmetic_eq_lem_24576 h_step_hyp_59470 p₁) (core_arithmetic_eq_lem_24576 h_step_hyp_3168 p₂)) h_step_hyp_50894
    ⟨x₁, hx₁, by simp [h₁x, h₂x]⟩ h_eq_hyp_1242
  refine ⟨k₁ * k₂ * k₃ * q, by positivity, h₁ ^ p₁ * h₂ ^ p₂ * h₃ ^ p₃,
    ⟨schemes_curves_prop_of_matrix_lem_10 (schemes_curves_prop_of_matrix_lem_10 (core_arithmetic_eq_lem_24576 h_step_hyp_59470 p₁) (core_arithmetic_eq_lem_24576 h_step_hyp_3168 p₂)) (core_arithmetic_eq_lem_24576 h_step_hyp_50894 p₃), fun y hy => ?_,
      max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃ * Real.exp (k₁ * k₂ * k₃ * C₀), fun y hy => ?_⟩,
    fun h0 => ?_⟩
  · simp [h_step_hyp_35302 y hy, hp₃]
  · have hα : 0 ≤ U.α y := by
      unfold MatrixLinearNs626.α Hyperbolic.matrixNormSumDef
      exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    have h_step_hyp_22250 : 0 ≤ B y + C₀ := by simpa using hC₀ y hy
    have step : ∀ {C t : ℝ} {f : X → ℂ}, ‖f y‖ ^ 2 ≤ C * Real.exp t → ∀ m : ℕ,
        ‖f y ^ m‖ ^ 2 ≤ max C 0 ^ m * Real.exp (m * t) := by
      intro C t f hf m
      rw [norm_pow, ← pow_mul, pow_mul', Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) m
    have e₁ := step (hC₁ y hy) p₁
    have e₂ := step (hC₂ y hy) p₂
    have e₃ := step (h_lt_hyp_1176 y hy) p₃
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, mul_pow] at e₁ e₂ e₃ ⊢
    have key : (p₁ : ℝ) * ((k₁ : ℝ) • (φ + (1 / (q : ℝ)) • U.α)) y +
        (p₂ : ℝ) * ((k₂ : ℝ) • (φ' + (1 / (q : ℝ)) • U.α)) y + (p₃ : ℝ) * ((k₃ : ℝ) • ((e : ℝ) • B - U.α)) y ≤
          ↑k₁ * ↑k₂ * ↑k₃ * C₀ + (((k₁ * k₂ * k₃ * q : ℕ) : ℝ) • ((a : ℝ) • φ + (b : ℝ) • φ' + B)) y := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [← sub_nonneg]
      have hd : ↑k₁ * ↑k₂ * ↑k₃ * C₀ + ↑(k₁ * k₂ * k₃ * q) * (↑a * φ y + ↑b * φ' y + B y) -
          (↑p₁ * (↑k₁ * (φ y + 1 / ↑q * U.α y)) + ↑p₂ * (↑k₂ * (φ' y + 1 / ↑q * U.α y)) +
            ↑p₃ * (↑k₃ * (↑e * B y - U.α y))) = ↑k₁ * ↑k₂ * ↑k₃ * ((B y + C₀) + U.α y) := by
        simp only [p₁, p₂, p₃, hq]
        push_cast
        field_simp
        ring
      rw [hd]
      positivity
    have matrix_linear_eq_lem_5150 := Real.exp_le_exp.2 key
    clear_value p₁ p₂ p₃ q
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at matrix_linear_eq_lem_5150
    have hM := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150
      (by positivity : (0 : ℝ) ≤ max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃)
    refine (mul_le_mul (mul_le_mul e₁ e₂ (by positivity) (by positivity)) e₃ (by positivity)
      (by positivity)).trans ?_
    linear_combination hM
  · have := congrFun h0 x
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this h_step_hyp_28288
    exact mul_ne_zero h_step_hyp_28288 (pow_ne_zero _ h₃x) this

end Arithmetic2.MilnorWood.Cone
