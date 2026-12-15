module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureNs944

theorem convex_measure_le_lem_958 {A : MatrixLinearNs110} (y x : A.M.F) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    norm_integral_eq_of_measurable_lem (y ⊞₂ ρ • x) * norm_integral_eq_of_measurable_lem x - ρ * norm_integral_eq_of_measurable_lem x ^ 2 ≤ tensorLiouvilleDef_126 y x + norm_integral_eq_of_measurable_lem y ^ 2 / (2 * ρ) := by
  have hN2 : norm_integral_eq_of_measurable_lem (y ⊞₂ ρ • x) ^ 2 = norm_integral_eq_of_measurable_lem y ^ 2 + (ρ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 + 2 * ρ * tensorLiouvilleDef_126 y x := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]; ring
  have hq : norm_integral_eq_of_measurable_lem (y ⊞₂ ρ • x) * norm_integral_eq_of_measurable_lem x - ρ * norm_integral_eq_of_measurable_lem x ^ 2 - tensorLiouvilleDef_126 y x ≤ norm_integral_eq_of_measurable_lem y ^ 2 / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (y ⊞₂ ρ • x) - ρ * norm_integral_eq_of_measurable_lem x)]
  linarith

end ConvexMeasureNs944

open ConvexMeasureNs944

theorem log_prime_sum_eq_zero_lem : ∃ C : ℝ, 0 < C ∧ ∀ (w : CombinatoricsGraphNs232) (y x : w.A.M.F) (R D o Hx Rx MatrixLinearNs2108 T : ℝ) (ρ t : ℝ≥0)
    (Qs : Finset Nat.Primes) (γ : Nat.Primes → ℝ), y.integrable_integral_eq_of_tendsto_lem = 0 → w.ConvexMeasureNs14 y R D o → CoreArithmeticNs3832 w.A x →
    norm_integral_eq_of_measurable_lem x ^ 2 ≤ Hx → w.ConvexMeasureNs14 (ρ • x) Rx MatrixLinearNs2108 (1 / (4 * T)) → 1 ≤ R → 1 ≤ Hx → 1 ≤ Rx → 0 ≤ MatrixLinearNs2108 →
    100 ≤ T → 0 ≤ o → o ≤ 1 → 1 ≤ ρ →
    (∀ P ∈ Qs, γ P ≤ w.IsZmodPrimeEqPred P y (t • x)) →
      w.ConvexMeasureNs14 (y ⊞₂ ρ • x) (2 * (R + Rx + 4))
        (D - ∑ P ∈ Qs, Real.log P * γ P +
          t * (∑ P ∈ Qs, Real.log P) * (tensorLiouvilleDef_126 y x + norm_integral_eq_of_measurable_lem y ^ 2 / (2 * ρ)) +
          C * t * (∑ P ∈ Qs, Real.log P) * (o + 1 / T) * Real.sqrt Hx + MatrixLinearNs2108 +
          2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T))
        (o + 1 / T) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w y x R D o Hx Rx MatrixLinearNs2108 T ρ t Qs γ hy0 hyA hx hxH h_step_hyp_53576 hR hH h_step_hyp_37832 h_ne_zero_hyp_872 hT h_le_hyp_1724 h_le_hyp_1830 hρ hγ
  obtain ⟨x₀, hx₀, hxe⟩ := hx
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_10326 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_lt_hyp_894 : (0 : ℝ) < ρ := by linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hx0 : x.integrable_integral_eq_of_tendsto_lem = 0 := by rw [← hxe]; exact (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx₀).1
  have hnx : norm_integral_eq_of_measurable_lem x ≤ Real.sqrt Hx := (le_abs_self _).trans (Real.abs_le_sqrt hxH)
  have hp0 : (ρ • x).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hx0, mul_zero]
  obtain ⟨w₁, h₁, hd₁⟩ := hyA
  have h_le_hyp_11480 : w.d.D w₁ ≤ D := h₁.ht
  let ν : MatrixLinearNs110.ConvexMeasureNs w.A :=
    ⟨Qs, fun P => (w.A.pl P).nu_2 (t • x), fun P => ((w.A.pl P).abs_eq_zero_lem_218 (t • x) (t • x)).2.1⟩
  have hδ : (0 : ℝ) < 1 / (16 * T) := by positivity
  have hδ1 : 1 / (16 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908, hν⟩ := log_le_lem_1408 w h₁ hp0 h_step_hyp_53576 hδ hδ1 hR h_step_hyp_37832 rfl rfl
  have h_lt_hyp_592 := hν ν
  simp only [artin_galois_eq_lem_7050] at h_lt_hyp_592
  have h_step_hyp_24144 : 2 * (R + Rx + 4) / (1 / (16 * T)) = 32 * (R + Rx + 4) * T := by field_simp; ring
  rw [h_step_hyp_24144] at h_lt_hyp_592
  have hE : 1 / (4 * T) + 8 * (1 / (16 * T)) ≤ 1 / T := by
    have : 1 / (4 * T) + 8 * (1 / (16 * T)) = 3 / 4 * (1 / T) := by field_simp; ring
    rw [this]
    have : 0 < 1 / T := by positivity
    linarith
  have h_mem_hyp_3636 : ∀ z : w.A.M.F, z.integrable_integral_eq_of_tendsto_lem = 0 → z.matrix_linear_eq_lem_3254 = z := fun z hz => by
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, hz, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
  have h_eq_zero_hyp_126 : (t • x).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hx0, mul_zero]
  have h_step_hyp_2118 : (y ⊞₂ ρ • x).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy0, hp0, add_zero]
  set L := ∑ P ∈ Qs, Real.log (P : ℕ) with hL
  have h_le_hyp_4022 : 0 ≤ L := Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have primeSpectrumIdealPrimeDef : logSumDef_12 ν = L * (t * norm_integral_eq_of_measurable_lem x) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * dist ((w.A.pl P).nu_2 (t • x)) Chain2.o = L * (t * norm_integral_eq_of_measurable_lem x)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [(w.A.pl P).abs_eq_zero_lem_38, h_mem_hyp_3636 _ h_eq_zero_hyp_126, convex_measure_eq_lem_6884]
  have hts' : logSumDef_12 ν ≤ L * t * Real.sqrt Hx := by
    rw [primeSpectrumIdealPrimeDef, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnx (mul_nonneg h_le_hyp_4022 matrix_linear_exists_lem_1318)
  have h_le_hyp_1946 : 0 ≤ logSumDef_12 ν := artin_galois_le_lem_3294 ν
  have hby : ∑ P ∈ Qs, Real.log (P : ℕ) * γ P ≤ zmodDef_96 ν y := by
    show _ ≤ ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b y ((w.A.pl P).nu_2 (t • x))
    exact Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hγ P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have val_fld_2332 : zmodDef_96 ν (y ⊞₂ ρ • x) - zmodDef_96 ν (ρ • x) ≤
      t * L * (tensorLiouvilleDef_126 y x + norm_integral_eq_of_measurable_lem y ^ 2 / (2 * ρ)) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (y ⊞₂ ρ • x) ((w.A.pl P).nu_2 (t • x)) -
        ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (ρ • x) ((w.A.pl P).nu_2 (t • x)) ≤ _
    rw [← Finset.sum_sub_distrib, hL, mul_comm (t : ℝ), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ diff_on_diff_exists_lem_8
    have mvpoly_poly_ideal_exists_lem_42 := (le_abs_self _).trans ((w.A.pl P).abs_le_lem_1136 (y ⊞₂ ρ • x) ((w.A.pl P).nu_2 (t • x)))
    rw [(w.A.pl P).abs_eq_zero_lem_38, h_mem_hyp_3636 _ h_step_hyp_2118, h_mem_hyp_3636 _ h_eq_zero_hyp_126, convex_measure_eq_lem_6884] at mvpoly_poly_ideal_exists_lem_42
    have hlo := ((w.A.pl P).convex_measure_eq_zero_lem_526 (ρ • x) (t • x)).1
    rw [h_mem_hyp_3636 _ hp0, h_mem_hyp_3636 _ h_eq_zero_hyp_126, convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266] at hlo
    have hk' := mul_le_mul_of_nonneg_left (convex_measure_le_lem_958 y x h_lt_hyp_894) matrix_linear_exists_lem_1318
    have e1 : (t : ℝ) * (norm_integral_eq_of_measurable_lem (y ⊞₂ ρ • x) * norm_integral_eq_of_measurable_lem x - ρ * norm_integral_eq_of_measurable_lem x ^ 2) =
        norm_integral_eq_of_measurable_lem (y ⊞₂ ρ • x) * (t * norm_integral_eq_of_measurable_lem x) - ρ * t * norm_integral_eq_of_measurable_lem x ^ 2 := by ring
    linarith
  have hw₁ := (abs_le.mp (abs_le_lem_2020 ν w₁ y)).1
  have h_le_hyp_1034 : dist w₁ y * logSumDef_12 ν ≤ o * logSumDef_12 ν := mul_le_mul_of_nonneg_right hd₁ h_le_hyp_1946
  have hdist : dist v (y ⊞₂ ρ • x) ≤ o + 1 / T := by
    have h1 := dist_triangle v (w₁ ⊞₂ ρ • x) (y ⊞₂ ρ • x)
    have h2 := convex_measure_eq_lem_7224 w₁ (ρ • x) y (ρ • x)
    rw [dist_self] at h2
    linarith
  have h_eq_hyp_9068 := (abs_le.mp (abs_le_lem_2020 ν v (y ⊞₂ ρ • x))).2
  have hvv' : dist v (y ⊞₂ ρ • x) * logSumDef_12 ν ≤ (o + 1 / T) * logSumDef_12 ν :=
    mul_le_mul_of_nonneg_right hdist h_le_hyp_1946
  have h_eq_hyp_8894 := mul_le_mul_of_nonneg_right hE h_le_hyp_1946
  have h_sum_hyp_8 : (2 * o + 2 * (1 / T)) * logSumDef_12 ν ≤ 100 * t * L * (o + 1 / T) * Real.sqrt Hx := by
    have h1 : (2 * o + 2 * (1 / T)) * logSumDef_12 ν ≤ (2 * (o + 1 / T)) * (L * t * Real.sqrt Hx) :=
      mul_le_mul (by linarith) hts' h_le_hyp_1946 (by positivity)
    have h2 : 0 ≤ (o + 1 / T) * (L * t * Real.sqrt Hx) := by positivity
    have matrix_linear_eq_lem_9940 : 100 * (t : ℝ) * L * (o + 1 / T) * Real.sqrt Hx = 100 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by
      ring
    have matrix_linear_eq_lem_662 : 2 * (o + 1 / T) * (L * t * Real.sqrt Hx) = 2 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by ring
    linarith
  have e2 : (2 * o + 2 * (1 / T)) * logSumDef_12 ν =
      o * logSumDef_12 ν + (o + 1 / T) * logSumDef_12 ν + 1 / T * logSumDef_12 ν := by ring
  refine ⟨v, ⟨core_arithmetic_eq_lem_15176.fin, core_arithmetic_eq_lem_15176.mean, core_arithmetic_eq_lem_15176.range, ?_⟩, hdist⟩
  linarith only [h_lt_hyp_592, h_le_hyp_11480, hw₁, h_le_hyp_1034, h_eq_hyp_9068, hvv', h_eq_hyp_8894, hby, val_fld_2332, h_sum_hyp_8, e2]

end ArtinDedekindLSeries
