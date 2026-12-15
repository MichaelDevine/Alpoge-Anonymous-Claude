import Mathlib
import Proofs.CoreArithmetic.ACoreArithmeticLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs164CoreArithmeticCard
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs980CombinatoricsGraph440
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs980

open Metric PolynomialRingsNs360.A.CombinatoricsGraphNs164

noncomputable section

theorem abs_le_lem_278 {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem core_arithmetic_subset_lem_4 {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ MatrixLinearNs4 := fun z hz => by
  have := (abs_le_lem_278 hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def IsCompactAbsLePred (core_arithmetic_le_lem_1694 : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ core_arithmetic_le_lem_1694 ≤ u.im ∧ u.im ≤ core_arithmetic_le_lem_1694 + 1}

theorem compact_abs_eq_lem_2 (core_arithmetic_le_lem_1694 : ℝ) : IsCompact (IsCompactAbsLePred core_arithmetic_le_lem_1694) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|core_arithmetic_le_lem_1694| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |core_arithmetic_le_lem_1694| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases core_arithmetic_le_lem_1694 <;> linarith
    linarith

theorem CardDiffOnDiffStruct (core_arithmetic_eq_lem_23628 : ArtinGaloisNs1548) (h7 : IsDiffOnDiffExistsPred4) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ MatrixLinearNs4, c a u α = sumDef_542 g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ MatrixLinearNs4, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ sumDef_200 core_arithmetic_le_lem_1694 : ℝ,
      CoreArithmeticNs1474 c r η (R ∩ {u | sumDef_200 ≤ u.im ∧ u.im ≤ core_arithmetic_le_lem_1694})
        ((max (core_arithmetic_le_lem_1694 - sumDef_200) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, h_eq_hyp_3808⟩ := h7 N δ g hg
  set h_mem_hyp_2270 := max κ 1 with h_le_hyp_2576
  have h_le_hyp_2326 : 1 ≤ h_mem_hyp_2270 := le_max_right _ _
  obtain ⟨PolynomialRingsNs2174, h_le_hyp_4848⟩ := core_arithmetic_eq_lem_23628 μ h_mem_hyp_2270 m p
  have hθ : 0 < matrixLinearDef_20 μ h_mem_hyp_2270 := matrix_linear_lt_lem_164 μ h_mem_hyp_2270 h_le_hyp_2326
  have h_le_hyp_10488 : matrixLinearDef_20 μ h_mem_hyp_2270 ≤ 1 := combinatorics_graph_le_lem_3162 μ h_mem_hyp_2270 h_le_hyp_2326
  have hε : 0 < matrixLinearDef_20 μ h_mem_hyp_2270 * (1 / 4) / 2 := by positivity
  obtain ⟨t, primeSpectrumIdealPrimeDef, htf, hcov⟩ := finite_cover_balls_of_compact (compact_abs_eq_lem_2 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * PolynomialRingsNs2174) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι matrix_eq_zero_lem_168 hc coeff_ne_zero_of_val_lem hr0 hr1 h_lt_hyp_1032 h_le_hyp_6070 sumDef_200 core_arithmetic_le_lem_1694
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ h_lt_hyp_1032]; linarith)
  have h_le_hyp_12796 : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ h_step_hyp_4124 ∈ R, CoreArithmeticNs1474 c r η (ball h_step_hyp_4124 (matrixLinearDef_20 μ h_mem_hyp_2270 * (1 / 4) / 2))
      (PolynomialRingsNs2174 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro h_step_hyp_4124 prop_fld_972
    obtain ⟨h_coeff_eq_hyp_16, h_eq_hyp_6272, core_arithmetic_eq_of_has_deriv_lem⟩ := prop_fld_972
    have h_step_hyp_38568 : ball h_step_hyp_4124 (3 * (1 / 4)) ⊆ MatrixLinearNs4 := core_arithmetic_subset_lem_4 (by linarith)
    apply h_le_hyp_4848 ι J c h_step_hyp_4124 (1 / 4) r η hι matrix_eq_zero_lem_168 (by norm_num) ?_ ?_ hr0 hr1 h_lt_hyp_1032 h_le_hyp_6070
    · intro a α
      by_cases hz : ∃ u ∈ MatrixLinearNs4, sumDef_542 g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := abs_le_lem_278 hζ
        rw [abs_lt] at hr hi
        have h_mem_hyp_586 : ζ ∈ CoreArithmeticNs3162 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := core_arithmetic_eq_lem_1468 _ _ _ _ _ _ _ (h_eq_hyp_3808 (w a α) hz ζ h_mem_hyp_586) le_rfl (le_max_left κ 1)
        refine combinatorics_graph_prop_lem_98 PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792 (by norm_num) (core_arithmetic_subset_lem_4 ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := h_mem_hyp_586.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_step_hyp_38568 hz')]
        exact hz z (h_step_hyp_38568 hz')
    · intro a
      obtain ⟨α, u, hu, h_ne_zero_hyp_446⟩ := coeff_ne_zero_of_val_lem a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ MatrixLinearNs4, sumDef_542 g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have h_mem_hyp_586 : h_step_hyp_4124 ∈ CoreArithmeticNs3162 := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, matrix_linear_ne_zero_lem_686, -⟩ := h_eq_hyp_3808 (w a α) hz h_step_hyp_4124 h_mem_hyp_586
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply matrix_linear_ne_zero_lem_686
      refine combinatorics_graph_eq_zero_lem_114 (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_step_hyp_38568 hz')]
      exact core_arithmetic_eq_lem_7230 z hz'
  have prod_prop_lem : ∀ core_arithmetic_le_lem_1694 : ℝ, 1 ≤ core_arithmetic_le_lem_1694 → CoreArithmeticNs1474 c r η (IsCompactAbsLePred core_arithmetic_le_lem_1694)
      (max ((htf.toFinset.card : ℝ) * PolynomialRingsNs2174) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro core_arithmetic_le_lem_1694 hy1
    let e := htf.toFinset.equivFin
    let matrix_linear_eq_lem_3254 : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((core_arithmetic_le_lem_1694 - 1 : ℝ) : ℂ) * Complex.I
    have h_mem_hyp_3636 : ∀ j, matrix_linear_eq_lem_3254 j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := primeSpectrumIdealPrimeDef (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [matrix_linear_eq_lem_3254] <;> linarith
    have hU := core_arithmetic_eq_lem_19698 ι J c r η htf.toFinset.card
      (fun j => ball (matrix_linear_eq_lem_3254 j) (matrixLinearDef_20 μ h_mem_hyp_2270 * (1 / 4) / 2))
      (fun _ => PolynomialRingsNs2174 * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (matrix_linear_eq_lem_3254 j) (h_mem_hyp_3636 j))
    refine core_arithmetic_prop_lem_3172 c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have matrix_linear_eq_lem_13028 : z - ((core_arithmetic_le_lem_1694 - 1 : ℝ) : ℂ) * Complex.I ∈ IsCompactAbsLePred 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov matrix_linear_eq_lem_13028)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((core_arithmetic_le_lem_1694 - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * PolynomialRingsNs2174) 0
      nlinarith
  obtain ⟨S, hS, h_step_hyp_57186⟩ := card_le_lem_994 1 sumDef_200 core_arithmetic_le_lem_1694 one_pos
  have := core_arithmetic_prop_of_card_abs_lem c r η (R ∩ {u | sumDef_200 ≤ u.im ∧ u.im ≤ core_arithmetic_le_lem_1694}) (fun u => ⌊u.im / 1⌋) S
    (max (core_arithmetic_le_lem_1694 - sumDef_200) 0 + 2) (max ((htf.toFinset.card : ℝ) * PolynomialRingsNs2174) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => h_step_hyp_57186 u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine core_arithmetic_prop_lem_3172 c r η (prod_prop_lem (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end PolynomialRingsNs360.A.CombinatoricsGraphNs980
