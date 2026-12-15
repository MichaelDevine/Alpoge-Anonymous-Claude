module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Line
variable {K : Type} [Field K]

theorem core_arithmetic_eq_lem_23794 {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {x y : OnePoint K}
    (hx : a * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 x).1 + b * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 x).2 = 0) (hy : a * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 y).1 + b * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 y).2 = 0) : x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2] at hx hy
      rcases hab with h | h
      · exact h hx
      · exact h (by simpa [hx] using hy)
  | coe u =>
    induction y using OnePoint.rec with
    | infty =>
      exfalso
      simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2] at hx hy
      rcases hab with h | h
      · exact h hy
      · exact h (by simpa [hy] using hx)
    | coe w =>
      simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2] at hx hy
      have ha : a ≠ 0 := by
        rintro rfl
        rcases hab with h | h
        · exact h rfl
        · exact h (by simpa using hx)
      have hm : a * (u - w) = 0 := by linear_combination hx - hy
      have huw := (mul_eq_zero.1 hm).resolve_left ha
      rw [sub_eq_zero] at huw
      rw [huw]

theorem core_arithmetic_ne_zero_lem_628 {s : OnePoint K} {q₁ q₂ : K} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (h : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * q₂ = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * q₁) : ∃ c : K, c ≠ 0 ∧ ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s = c • (q₁, q₂) := by
  induction s using OnePoint.rec with
  | infty =>
    simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2] at h
    have h1 : q₁ ≠ 0 := by
      rcases hq with hq | hq
      · exact hq
      · exact absurd h hq
    refine ⟨q₁⁻¹, inv_ne_zero h1, ?_⟩
    simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, h, h1]
  | coe u =>
    simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2] at h
    have h2 : q₂ ≠ 0 := by
      intro h2
      rcases hq with hq | hq
      · exact hq (by rw [← h, h2, mul_zero])
      · exact hq h2
    refine ⟨q₂⁻¹, inv_ne_zero h2, ?_⟩
    simp only [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul]
    ext
    · simp only
      rw [← h]
      field_simp
    · simp only
      field_simp

theorem core_arithmetic_eq_lem_770 [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (q : K × K) {c : K} (hc : c ≠ 0) :
    D.matrixLinearDef_38.convex_measure_eq_lem_120 (c • q) = D.matrixLinearDef_38.convex_measure_eq_lem_120 q := by
  apply FilteredRingGrading.ext
  funext a
  simp only [ConvexMeasureNs2026.CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  exact ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_le_lem_1786 _ q hc

theorem core_arithmetic_eq_lem_13646 [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {q : K × K} (hq : D.MatrixLinearNs2764 q) :
    D.matrixLinearDef_38.convex_measure_eq_lem_120 q = D.convex_measure_eq_lem_120 q := by
  apply FilteredRingGrading.ext
  funext a
  simp only [ConvexMeasureNs2026.CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106, D.matrix_linear_eq_lem_7882 hq]
  exact D.matrix_le_lem_62 _ hq

end Line

theorem core_arithmetic_le_lem_4020 {S δ r X Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hr0 : 0 ≤ r) (hr : r ≤ S)
    (hX : X ≤ 2 * S * (S + 6000 * S ^ 3)) (hΛ : S ^ 20 ≤ Λ) : 16 * r * X / δ ^ 2 / (1 * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [one_mul, div_div, div_le_iff₀ (by positivity)]
  have h_step_hyp_24836 : (10 : ℝ) ^ 24 ≤ S ^ 12 := by
    calc (10 : ℝ) ^ 24 = 100 ^ 12 := by norm_num
      _ ≤ S ^ 12 := pow_le_pow_left₀ (by norm_num) hS 12
  have h_abs_le_hyp_62 : 1 ≤ S ^ 3 * δ ^ 3 := by
    have h1 : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (S * δ) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = S ^ 3 * δ ^ 3 := by ring
  have hrX : 16 * r * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by
    rcases le_or_gt X 0 with h_step_hyp_61424 | h_step_hyp_61424
    · have : 16 * r * X ≤ 0 := by nlinarith
      have : 0 ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by positivity
      linarith
    · have h1 : 16 * r * X ≤ 16 * S * X := by nlinarith
      have h2 : 16 * S * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by nlinarith
      linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ S ^ 17 := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith
    have h5 : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ 192032 * S ^ 5 := by nlinarith [pow_pos hS0 3, pow_pos hS0 5]
    have core_arithmetic_eq_lem_23628 : 192032 * S ^ 5 ≤ S ^ 12 * S ^ 5 := by nlinarith [pow_pos hS0 5]
    calc _ ≤ 192032 * S ^ 5 := h5
      _ ≤ S ^ 12 * S ^ 5 := core_arithmetic_eq_lem_23628
      _ = S ^ 17 := by ring
  have hfin : S ^ 17 ≤ δ * (δ ^ 2 * Λ) := by
    calc S ^ 17 = S ^ 20 / S ^ 3 := by rw [eq_div_iff (by positivity)]; ring
      _ ≤ Λ / S ^ 3 := by gcongr
      _ ≤ Λ * δ ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = δ * (δ ^ 2 * Λ) := by ring
  linarith

end AnalyticZeroFree
