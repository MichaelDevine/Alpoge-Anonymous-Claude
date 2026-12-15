import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace PolynomialRingsNs1154

open MeasureTheory Set
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

def ConvexMeasureNs48 (n : ℕ) : Prop := ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.IsMvpolyPolyAbsNeZeroPred2 → (∀ i, U.ComplexAnalyticNs154 (g i)) → 0 ≤ c →
    ∀ x₀ ∈ U.Ω, 0 < cont_measurable_norm_eq_lem g x₀ →
    ∃ F ∈ U.submoduleDef_2 (U.convexMeasureDef_24 g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.abs_le_lem_6 (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.mass_2 (fun x => ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (n + 1) x) ≤
        ENNReal.ofReal ((C : ℝ) * (1 + matrixNormSumDef (U.p x₀)) ^ n * cont_measurable_norm_eq_lem g x₀ ^ (-c))

theorem polynomial_rings_le_lem_1180 {m : ℕ} (v : Space2 m) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_eq_lem_404 {m : ℕ} (v : Space2 (m + 1)) : matrixNormSumDef v = ‖v 0‖ ^ 2 + matrixNormSumDef (Fin.tail v : Space2 m) := by
  unfold matrixNormSumDef
  rw [Fin.sum_univ_succ]
  rfl

theorem integral_eq_lem_8 (G : Space2 0 → ℝ≥0∞) : ∫⁻ ξ, G ξ = G 0 := by
  have h : G = fun _ => G 0 := funext fun ξ => congrArg G (Subsingleton.elim ξ 0)
  rw [h, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem mvpoly_poly_eq_lem_20 : ConvexMeasureNs48 0 := by
  classical
  refine ⟨1, ?_⟩
  intro X _ U ι _ g c _ _ _ x₀ hx₀ hs
  let F : X → ℂ := fun x => if x = x₀ then 1 else 0
  have hsum : U.mass_2 (fun x => ‖F x‖ₑ ^ 2 * U.convexMeasureDef_24 g c (0 + 1) x) =
      ENNReal.ofReal (cont_measurable_norm_eq_lem g x₀ ^ (-c)) := by
    unfold MatrixLinearNs626.mass_2
    rw [integral_eq_lem_8]
    have hmem : x₀ ∈ U.abs_le_lem_6 0 := ⟨hx₀, Subsingleton.elim _ _⟩
    rw [tsum_eq_single (⟨x₀, hmem⟩ : U.abs_le_lem_6 0)]
    · simp only [F, MatrixLinearNs626.convexMeasureDef_24, ite_true]
      have h0 : matrixNormSumDef (U.p x₀) = 0 := by simp [matrixNormSumDef]
      rw [h0, ENNReal.ofReal_rpow_of_pos hs]
      simp
    · intro y hy
      have : (y : X) ≠ x₀ := fun h => hy (Subtype.ext h)
      simp [F, this]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro O σ _
    have h : F ∘ σ = fun _ => (F ∘ σ) 0 := funext fun ξ => congrArg (F ∘ σ) (Subsingleton.elim ξ 0)
    rw [h]
    exact differentiableOn_const _
  · intro x hx
    have : x ≠ x₀ := fun h => hx (h ▸ hx₀)
    simp [F, this]
  · rw [hsum]; exact ENNReal.ofReal_lt_top
  · simp [F]
  · intro x _ coeff_ne_zero_of_val_lem
    simp [F, coeff_ne_zero_of_val_lem]
  · rw [hsum]
    simp

theorem matrix_linear_ne_zero_lem_742 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (x₀ : X)
    (h : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0) :
    (U.slice (Fin.cons (U.p x₀ 0) 0)).Δ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (MvPolynomial.eval (Fin.tail (U.p x₀))) h0
  simp only [MatrixLinearNs626.slice, map_zero] at h1
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] at h1
  rw [MvPolynomial.eval]
  convert h1 using 2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.tail]

theorem computable_eq_lem_30 (h_diff_on_diff_hyp : IsMvpolyPolyMatrixExistsPred160) (schemes_curves_eq_lem_3492 : ArtinGaloisDefsNs) (n : ℕ) (ih : ConvexMeasureNs48 n) : ConvexMeasureNs48 (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := ih
  obtain ⟨C₂, hC₂⟩ := schemes_curves_eq_lem_3492 n
  refine ⟨C₂ * C₁, ?_⟩
  intro X _ U ι _ g c hU hg hc x₀ hx₀ hs
  set a : Space2 (n + 1) := Fin.cons (U.p x₀ 0) 0 with ha
  have hΔ : (U.slice a).Δ ≠ 0 := matrix_linear_ne_zero_lem_742 U x₀ (hU.2.1 x₀ hx₀)
  obtain ⟨hS, -, h_step_hyp_57534, -⟩ := (h_diff_on_diff_hyp n X U hU).2 a hΔ
  have h_mem_hyp_3954 : ∀ x ∈ U.Ω, U.p x 0 = U.p x₀ 0 → x ∈ (U.slice a).Ω := by
    intro x hx hx0
    refine ⟨hx, ?_⟩
    simp [a, hx0]
  have h_mem_hyp_2762 : x₀ ∈ (U.slice a).Ω := h_mem_hyp_3954 x₀ hx₀ rfl
  obtain ⟨f, hf, hf1, core_arithmetic_eq_zero_lem_46, hfm⟩ :=
    hC₁ X (U.slice a) ι g c hS (fun i => h_step_hyp_57534 _ (hg i)) hc x₀ h_mem_hyp_2762 hs
  obtain ⟨F, hF, hFf, h_eq_hyp_1120⟩ := hC₂ X U a ι g c (n + 1) hU hΔ hg hc (by omega) f hf
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hFf h_mem_hyp_2762]; exact hf1
  · intro x hx coeff_ne_zero_of_val_lem
    have hxp : U.p x = U.p x₀ := hx.2
    have hxS : x ∈ (U.slice a).Ω := h_mem_hyp_3954 x hx.1 (by rw [hxp])
    rw [hFf hxS]
    refine core_arithmetic_eq_zero_lem_46 x ⟨hxS, ?_⟩ coeff_ne_zero_of_val_lem
    show Fin.tail (U.p x) = Fin.tail (U.p x₀)
    rw [hxp]
  · have hna : matrixNormSumDef a = ‖U.p x₀ 0‖ ^ 2 := by
      rw [norm_eq_lem_404]
      have : matrixNormSumDef (Fin.tail a : Space2 n) = 0 := by simp [matrixNormSumDef, a, Fin.tail]
      rw [this]; simp [a]
    have hnp := norm_eq_lem_404 (U.p x₀)
    have hT := polynomial_rings_le_lem_1180 (Fin.tail (U.p x₀) : Space2 n)
    have hA : 0 ≤ ‖U.p x₀ 0‖ ^ 2 := by positivity
    have mvpoly_poly_supp_mem_lem_114 : 0 ≤ cont_measurable_norm_eq_lem g x₀ ^ (-c) := Real.rpow_nonneg hs.le _
    have key : (1 + matrixNormSumDef a) * (1 + matrixNormSumDef (Fin.tail (U.p x₀) : Space2 n)) ^ n ≤
        (1 + matrixNormSumDef (U.p x₀)) ^ (n + 1) := by
      rw [pow_succ', hna, hnp]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) n)
        (pow_nonneg (by linarith) n) (by linarith)
    calc _ ≤ _ := h_eq_hyp_1120
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (1 + matrixNormSumDef a) * ENNReal.ofReal
            ((C₁ : ℝ) * (1 + matrixNormSumDef ((U.slice a).p x₀)) ^ n * cont_measurable_norm_eq_lem g x₀ ^ (-c)) := by gcongr
      _ = ENNReal.ofReal ((C₂ : ℝ) * (1 + matrixNormSumDef a) *
            ((C₁ : ℝ) * (1 + matrixNormSumDef (Fin.tail (U.p x₀) : Space2 n)) ^ n * cont_measurable_norm_eq_lem g x₀ ^ (-c))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_mul C₂.coe_nonneg,
            ← ENNReal.ofReal_mul (p := (C₂ : ℝ) * (1 + matrixNormSumDef a))
              (mul_nonneg C₂.coe_nonneg (by linarith [polynomial_rings_le_lem_1180 a]))]
          rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e1 : (C₂ : ℝ) * (1 + matrixNormSumDef a) *
              ((C₁ : ℝ) * (1 + matrixNormSumDef (Fin.tail (U.p x₀) : Space2 n)) ^ n * cont_measurable_norm_eq_lem g x₀ ^ (-c)) =
              ((C₂ : ℝ) * C₁ * cont_measurable_norm_eq_lem g x₀ ^ (-c)) *
                ((1 + matrixNormSumDef a) * (1 + matrixNormSumDef (Fin.tail (U.p x₀) : Space2 n)) ^ n) := by ring
          have e2 : (C₂ : ℝ) * C₁ * (1 + matrixNormSumDef (U.p x₀)) ^ (n + 1) * cont_measurable_norm_eq_lem g x₀ ^ (-c) =
              ((C₂ : ℝ) * C₁ * cont_measurable_norm_eq_lem g x₀ ^ (-c)) * (1 + matrixNormSumDef (U.p x₀)) ^ (n + 1) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left key
            (mul_nonneg (mul_nonneg C₂.coe_nonneg C₁.coe_nonneg) mvpoly_poly_supp_mem_lem_114)

theorem all (h_diff_on_diff_hyp : IsMvpolyPolyMatrixExistsPred160) (schemes_curves_eq_lem_3492 : ArtinGaloisDefsNs) : ∀ n, ConvexMeasureNs48 n
  | 0 => mvpoly_poly_eq_lem_20
  | n + 1 => computable_eq_lem_30 h_diff_on_diff_hyp schemes_curves_eq_lem_3492 n (all h_diff_on_diff_hyp schemes_curves_eq_lem_3492 n)

end PolynomialRingsNs1154

theorem PolynomialRingsNs1154 : IsCoreArithmeticEqPred202 := by
  intro _ h_diff_on_diff_hyp schemes_curves_eq_lem_3492 n
  obtain ⟨C, hC⟩ := PolynomialRingsNs1154.all h_diff_on_diff_hyp schemes_curves_eq_lem_3492 n
  exact ⟨C, hC⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs144
