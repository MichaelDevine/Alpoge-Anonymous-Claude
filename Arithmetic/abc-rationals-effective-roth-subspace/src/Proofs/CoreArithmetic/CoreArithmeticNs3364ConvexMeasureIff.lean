import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart20
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMove

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

section
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

private theorem convex_measure_iff_lem_88 (U : A.M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : A.M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by norm_num),
    FilteredRingGrading.convex_measure_eq_lem_5914 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, h₀, h₁]

private theorem core_arithmetic_eq_lem_1964 (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.convex_measure_eq_lem_1554 (N : ℝ≥0) 0 y

private theorem core_arithmetic_le_lem_3930 {y : A.M.F} {R : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.sum_mem_lem_882 (MatrixLinearNs110.ConvexMeasureNs.triv A) polynomial_rings_eq_lem_7266 hy
  simp only [d.convex_measure_eq_zero_lem_158, d.convex_measure_eq_lem_5944] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (polynomial_rings_eq_lem_7266.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.matrix_log_prime_eq_zero_lem, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.matrix_linear_eq_zero_lem_1686, neg_zero]

private theorem log_le_lem_1636 {C : ℝ} (hC : d.IsLogLePred24 C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.convex_measure_eq_zero_lem_158] using d.log_le_lem_1104 (MatrixLinearNs110.ConvexMeasureNs.triv A) hC one_pos
    (by exact_mod_cast hR) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (convex_measure_iff_lem_166.2 hy) (convex_measure_iff_lem_166.2 hz)

end

namespace CombinatoricsGraphNs514
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n}

namespace CombinatoricsGraphNs1010
variable (h : K.CombinatoricsGraphNs1010)
include h

private theorem log_le_lem_276 :
    K.level.schemesCurvesDef_788 * K.level.core_arithmetic_le_lem_1038 * Real.log (2 * K.level.core_arithmetic_le_lem_1038 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.schemesCurvesDef_788 := K.level.finrank_lt_lem_104.nonneg
  have ArtinGaloisNs1956 : (1 : ℝ) ≤ K.level.core_arithmetic_le_lem_1038 := by exact_mod_cast K.level.prop_fld_876
  have matrixLinearDef_900 : Real.log (2 * K.level.core_arithmetic_le_lem_1038 / 1) ≤ 2 * K.level.core_arithmetic_le_lem_1038 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.schemesCurvesDef_788 * K.level.core_arithmetic_le_lem_1038 * Real.log (2 * K.level.core_arithmetic_le_lem_1038 / 1)
      ≤ K.level.schemesCurvesDef_788 * K.level.core_arithmetic_le_lem_1038 * (2 * K.level.core_arithmetic_le_lem_1038) := by gcongr
    _ = 2 * K.level.schemesCurvesDef_788 * (K.level.core_arithmetic_le_lem_1038 : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.matrix_linear_le_lem_536
    _ ≤ K.J := div_le_self h.core_arithmetic_le_lem_4924.le (h.core_arithmetic_le_lem_3050 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem core_arithmetic_le_lem_1206 {y : A.M.F} {c : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : ConvexMeasureNs2026.ConvexMeasureNs836 y K.level.core_arithmetic_le_lem_1038 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem core_arithmetic_le_lem_3738 {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.core_arithmetic_le_lem_914 i).le h_step_hyp_18308))
    h.core_arithmetic_le_lem_4090.le

private theorem core_arithmetic_le_lem_620 {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.core_arithmetic_le_lem_4090
  gcongr
  exact h.core_arithmetic_le_lem_3718

end CombinatoricsGraphNs1010

theorem CoreArithmeticNs656.low (h : K.CombinatoricsGraphNs1010) {c : ℕ} {y : A.M.F} (hy : K.CoreArithmeticNs656 c y)
    (hc : c ≤ K.Q ^ 60) : K.level.ArtinGaloisNs2078 y :=
  ⟨hy.1, h.core_arithmetic_le_lem_1206 hy.2.1 hc,
    hy.2.2.trans ((h.core_arithmetic_le_lem_3738 (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem CoreArithmeticNs656.core_arithmetic_prop_lem_3634 (h : K.CombinatoricsGraphNs1010) {c : ℕ} {y : A.M.F} (hy : K.CoreArithmeticNs656 c y)
    (hc : c ≤ K.Q ^ 10) : K.PolynomialRingsNs1056 y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.core_arithmetic_le_lem_3738 (by exact_mod_cast hc))⟩

theorem PolynomialRingsNs1056.low (h : K.CombinatoricsGraphNs1010) {y : A.M.F} (hy : K.PolynomialRingsNs1056 y) : K.level.ArtinGaloisNs2078 y :=
  ⟨hy.1, h.core_arithmetic_le_lem_1206 hy.2.1 (Nat.pow_le_pow_right (by have := h.prop_fld_278; omega) (by norm_num)),
    hy.2.2.trans ((h.core_arithmetic_le_lem_620 (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem CoreArithmeticNs656.mono (h : K.CombinatoricsGraphNs1010) {c c' : ℕ} {y : A.M.F} (hy : K.CoreArithmeticNs656 c y)
    (hc : c ≤ c') : K.CoreArithmeticNs656 c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.core_arithmetic_le_lem_4090.le)⟩

theorem core_arithmetic_eq_lem_12692 (g : SchemesCurvesNs400) {y : A.M.F} (hy : A.ConvexMeasureReductionNs2 y) : d.D (g • y) = d.D y :=
  d.convex_measure_eq_lem_2552 g hy

theorem core_arithmetic_eq_lem_25076 (g : SchemesCurvesNs400) {y : A.M.F} (hy : A.ConvexMeasureReductionNs2 y) : norm_integral_eq_of_measurable_lem (g • y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
  ConvexMeasureNs118.combinatorics_graph_eq_lem_1390 g y

theorem CoreArithmeticNs656.smul (h : K.CombinatoricsGraphNs1010) (g : SchemesCurvesNs400) {c : ℕ} {y : A.M.F} (hy : K.CoreArithmeticNs656 c y) :
    K.CoreArithmeticNs656 c (g • y) :=
  ⟨hy.1.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hy.2.1 g, (d.convex_measure_eq_lem_2552 g hy.1).trans_le hy.2.2⟩

theorem CoreArithmeticNs540.smul (h : K.CombinatoricsGraphNs1010) (g : SchemesCurvesNs400) {y : A.M.F} (hf : A.ConvexMeasureReductionNs2 y) (hy : K.CoreArithmeticNs540 y) :
    K.CoreArithmeticNs540 (g • y) :=
  ⟨CoreArithmeticNs1618.convex_measure_le_lem_210 hy.1 g, (d.convex_measure_eq_lem_2552 g hf).trans_le hy.2⟩

theorem PolynomialRingsNs1056.smul (h : K.CombinatoricsGraphNs1010) (g : SchemesCurvesNs400) {y : A.M.F} (hy : K.PolynomialRingsNs1056 y) :
    K.PolynomialRingsNs1056 (g • y) :=
  ⟨hy.1.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hy.2.1 g, (d.convex_measure_eq_lem_2552 g hy.1).trans_le hy.2.2⟩

theorem CoreArithmeticNs656.abs_eq_zero_lem_246 (h : K.CombinatoricsGraphNs1010) {c c' : ℕ} {y y' : A.M.F} (hy : K.CoreArithmeticNs656 c y)
    (hy' : K.CoreArithmeticNs656 c' y') (hc : c + c' ≤ K.Q ^ 60) : K.CoreArithmeticNs656 (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
  obtain ⟨h_eq_hyp_1952, hI', hD'⟩ := hy'
  have hB := log_le_lem_1636 K.level.finrank_lt_lem_104.box K.level.prop_fld_876 polynomial_rings_eq_lem_7266 h_eq_hyp_1952
    (h.core_arithmetic_le_lem_1206 hI ((Nat.le_add_right _ _).trans hc))
    (h.core_arithmetic_le_lem_1206 hI' ((Nat.le_add_left _ _).trans hc))
  have coreArithmeticDef_2634 := h.log_le_lem_276
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨polynomial_rings_eq_lem_7266.box h_eq_hyp_1952, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem CoreArithmeticNs656.polynomial_rings_eq_zero_lem_4 (h : K.CombinatoricsGraphNs1010) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.CoreArithmeticNs656 c y) :
    K.CoreArithmeticNs656 (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [core_arithmetic_eq_lem_1964, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem CoreArithmeticNs540.core_arithmetic_prop_lem_3482 (h : K.CombinatoricsGraphNs1010) {y : A.M.F} (hf : A.ConvexMeasureReductionNs2 y)
    (hy : K.CoreArithmeticNs540 y) : K.CoreArithmeticNs656 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, core_arithmetic_eq_lem_1964]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem CoreArithmeticNs656.matrix_linear_eq_lem_192 (h : K.CombinatoricsGraphNs1010) {c : ℕ} {y : A.M.F} (hy : K.CoreArithmeticNs656 c y) (l : ℤ) :
    A.ConvexMeasureNs104 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (core_arithmetic_le_lem_3930 hy.1 hy.2.1 l).trans hy.2.2⟩

theorem core_arithmetic_prop_lem_1408 (h : K.CombinatoricsGraphNs1010) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.ConvexMeasureNs104 T) (IsPolyCoeffNatDegLePred6 : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.CoreArithmeticNs656 1 x) :
    K.PolynomialRingsNs1056 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) ∧ K.PolynomialRingsNs1056 (x ⊞₂ (N : ℝ≥0) • FilteredRingGrading.propIndicator T) := by
  obtain ⟨fx, h_eq_hyp_9140, h_coeff_ne_zero_hyp_14⟩ := hx
  have CoreArithmeticNs646 := h.core_arithmetic_le_lem_4090
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  have matrixLinearDef_580 : A.ConvexMeasureReductionNs2 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) := (MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator hT).smul _
  have h_step_hyp_37866 : ConvexMeasureNs2026.ConvexMeasureNs836 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T : A.M.F) (N * 1) := (convex_measure_iff_lem_88 T).smul N
  have h_step_hyp_36800 : d.D ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.core_arithmetic_le_lem_914 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [core_arithmetic_eq_lem_1964, d.convex_measure_eq_lem_822]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have h_le_hyp_9270 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.core_arithmetic_le_lem_5590 (i := 0) (j := 10) (by norm_num))
  have h_le_hyp_11670 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨matrixLinearDef_580, h_step_hyp_37866.mono (by rw [mul_one]; exact hN.trans h_le_hyp_11670),
    h_step_hyp_36800.trans (h.core_arithmetic_le_lem_620 (by norm_num))⟩, ?_⟩
  have h_le_hyp_14250 : K.ρ ≤ K.level.core_arithmetic_le_lem_1038 :=
    (Nat.le_mul_of_pos_left _ (h.core_arithmetic_le_lem_418 60)).trans h.low.1
  have hB := log_le_lem_1636 K.level.finrank_lt_lem_104.box K.level.prop_fld_876 fx matrixLinearDef_580
    (h_eq_hyp_9140.mono (by rw [one_mul]; exact h_le_hyp_14250)) (h_step_hyp_37866.mono (by rw [mul_one]; exact hN.trans h_le_hyp_14250))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_hyp_9270
  refine ⟨fx.box matrixLinearDef_580, (h_eq_hyp_9140.box h_step_hyp_37866).mono (by omega), ?_⟩
  have coreArithmeticDef_2634 := h.log_le_lem_276
  have PolynomialRingsNs244 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left CoreArithmeticNs646.le (one_le_mul_of_one_le_of_one_le (h.core_arithmetic_le_lem_3050 9) h_step_hyp_18308)
  have h_step_hyp_52376 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.core_arithmetic_le_lem_3370 (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at h_coeff_ne_zero_hyp_14
  linarith

theorem core_arithmetic_eq_lem_11552 (h : K.CombinatoricsGraphNs1010) : K.CoreArithmeticNs656 0 0 :=
  ⟨MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by rw [zero_mul]; exact ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20,
    by rw [d.witt_subspace_eq_lem_1384, Nat.cast_zero, zero_mul]⟩

end CombinatoricsGraphNs514

end ExplicitBounds.CoreArithmeticNs3364
