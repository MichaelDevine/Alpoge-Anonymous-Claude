module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart82
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois198
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart47
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs952
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

namespace ArtinGaloisNs2058
open PlacedTensorLiouville.MatrixLinearNs370
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_lem_1214 (h : Ext L) : mass_2 (h.W.M.Sub Unit) = 1 := by
  rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass

theorem convex_measure_eq_lem_1128 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : h.W.M.F} {δ R : ℝ} (hy : ConvexMeasureNs1194 y δ R) :
    ConvexMeasureNs1194 (h.W.matrix_linear_eq_lem_120 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_lem_2926, h1 a]
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h2, map_top]
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h3 a ha, map_bot]

theorem artin_galois_eq_lem_3324 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.matrix_linear_eq_lem_120 g (y.convex_measure_le_lem_8 A) = (h.W.matrix_linear_eq_lem_120 g y).convex_measure_le_lem_8 A := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954, ConvexMeasureNs210.convex_measure_eq_lem_2926]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem artin_galois_prop_lem_1222 {h : Ext L} {K : Finset CombinatoricsGraphNs16} {y : h.W.M.F} (hy : ConvexMeasureConeNs26 K y) (A : ℝ≥0) :
    ConvexMeasureConeNs26 K (y.convex_measure_le_lem_8 A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
  rw [artin_galois_eq_lem_3324, e]

theorem artin_galois_prop_lem_2510 {h : Ext L} {K K' : Finset CombinatoricsGraphNs16} {x x' : h.W.M.F} (hx : ConvexMeasureConeNs26 K x)
    (hx' : ConvexMeasureConeNs26 K' x') : ConvexMeasureConeNs26 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e e' ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4974, e, e']

theorem artin_galois_iff_lem_240 {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

theorem artin_galois_prop_lem_1852 {L' : Type} [CoreArithmeticExtendNs4 L'] {w : FilteredRingGrading L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : ConvexMeasureNs1194 w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (h_step_hyp_11562 : (A : ℝ) ≤ R) : ConvexMeasureNs1194 (w.convex_measure_le_lem_8 A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := artin_galois_iff_lem_240 hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact artin_galois_iff_lem_240 hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954]
    by_cases polynomial_rings_lt_lem_106 : a ≤ -(A : ℝ)
    · rw [if_pos polynomial_rings_lt_lem_106, if_pos ((e1 a).1 polynomial_rings_lt_lem_106)]
    · rw [if_neg polynomial_rings_lt_lem_106, if_neg (mt (e1 a).2 polynomial_rings_lt_lem_106)]
      by_cases matrix_linear_eq_lem_2406 : a ≤ (A : ℝ)
      · rw [if_pos matrix_linear_eq_lem_2406, if_pos ((e2 a).1 matrix_linear_eq_lem_2406)]
        exact h1 a
      · rw [if_neg matrix_linear_eq_lem_2406, if_neg (mt (e2 a).2 matrix_linear_eq_lem_2406)]
  · rw [FilteredRingGrading.convex_measure_le_lem_2954, if_pos (by linarith)]
  · have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := A.2
    rw [FilteredRingGrading.convex_measure_le_lem_2954, if_neg (by linarith), if_neg (by linarith)]

theorem artin_galois_eq_lem_5260 {L' : Type} [CoreArithmeticExtendNs4 L'] {y : FilteredRingGrading L'} {δ R : ℝ} (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.convex_measure_le_lem_8 A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply ConvexMeasureExactNs.convex_measure_le_lem_2782
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have h_eq_hyp_8048 : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have h_dvd_hyp_98 : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast h_eq_hyp_8048
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h_eq_hyp_32 := (div_lt_iff₀ hδ).1 (h7.trans_le h_dvd_hyp_98)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

theorem disjoint_exists_lem (h : ConvexMeasureReductionNs L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (MatrixLinearNs1282 v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 MatrixLinearNs1282 → ConvexMeasureNs1194 MatrixLinearNs1282 δ (R + 1) →
    MatrixLinearNs370.ConvexMeasureConeNs26 J' MatrixLinearNs1282 → h.ConvexMeasureReductionNs2 v₀ → ConvexMeasureNs1194 v₀ δ R → MatrixLinearNs370.ConvexMeasureConeNs26 K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 v ∧ ConvexMeasureNs1194 v (δ / 2 ^ j) R ∧
      MatrixLinearNs370.ConvexMeasureConeNs26 K v ∧ Disjoint K (J' ∪ I') ∧ MatrixLinearNs370.absDef_564 v = MatrixLinearNs370.absDef_564 v₀ ∧
      norm_integral_eq_of_measurable_lem v ^ 2 - norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 v₀) ^ 2 = (norm_integral_eq_of_measurable_lem v₀ ^ 2 - norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 v₀) ^ 2) / 2 ^ j ∧
      h.height_2 (MatrixLinearNs1282 ⊞₂ v) ≤ h.height_2 (MatrixLinearNs1282 ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := core_arithmetic_le_of_inj_lem_6 h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro MatrixLinearNs1282 v₀ R δ J' K₀ I' h_step_hyp_61868 h_step_hyp_17578 h_step_hyp_19952 h_step_hyp_12006 h_step_hyp_20720 h_step_hyp_36848 h_disjoint_hyp_28 hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, h_step_hyp_12006, by simpa using h_step_hyp_20720, h_step_hyp_36848, h_disjoint_hyp_28, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, h_step_hyp_31844, h_eq_hyp_2232, h_step_hyp_16782, h_ideal_eq_hyp_44, abs_sum_le_lem_246, h_eq_hyp_8526, h_mem_hyp_70⟩ := ih
    have h_le_hyp_3750 : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', h_deriv_hyp_28, hn', h_lt_hyp_1960⟩ :=
      hC₁ MatrixLinearNs1282 v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' h_step_hyp_61868 h_step_hyp_17578 h_step_hyp_19952 h_step_hyp_31844 h_eq_hyp_2232 h_step_hyp_16782 h_ideal_eq_hyp_44
        Nat.one_le_two_pow h_le_hyp_3750 (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', h_deriv_hyp_28.trans abs_sum_le_lem_246, ?_, ?_⟩
    · have e : norm_integral_eq_of_measurable_lem v ^ 2 = norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 v₀) ^ 2 +
          (norm_integral_eq_of_measurable_lem v₀ ^ 2 - norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', abs_sum_le_lem_246, e, pow_succ]
      ring
    · have h_step_hyp_24144 : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [h_step_hyp_24144] at h_lt_hyp_1960
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have h_le_hyp_4022 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have h_log_supp_eq_hyp : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) h_le_hyp_4022
      have h1 := mul_le_mul_of_nonneg_left h_log_supp_eq_hyp hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

theorem log_le_lem_632 {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (h_abs_le_hyp_62 : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have h_lt_hyp_582 : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have h_le_hyp_13276 : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at h_le_hyp_13276
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have schemes_curves_mem_lem_272 : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have core_arithmetic_eq_lem_1694 : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_lt_hyp_526 : 0 < R / δ := by positivity
  have h_le_hyp_2840 : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log h_lt_hyp_526 (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have h_le_hyp_6592 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have h_eq_hyp_8506 : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have matrix_linear_eq_lem_9940 : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [matrix_linear_eq_lem_9940]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have artin_galois_exists_lem_838 : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨h_le_hyp_2840, h_le_hyp_6592, ?_⟩
  have := mul_le_mul core_arithmetic_eq_lem_1694 h_eq_hyp_8506 h_le_hyp_6592 (by linarith)
  linarith

theorem artin_galois_le_lem_2396 {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (h_mem_hyp_26 : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (h_abs_hyp_60 : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h_le_hyp_12872 : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have h_le_hyp_9542 : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) h_mem_hyp_26
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end ArtinGaloisNs2058

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

set_option maxHeartbeats 800000 in
theorem artin_galois_le_of_disjoint_lem_6 : ∃ C : ℝ, ∀ (MatrixLinearNs1282 : h.W.M.F) (R s δ : ℝ) (J' I' : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 MatrixLinearNs1282 →
    ConvexMeasureNs1194 MatrixLinearNs1282 δ (R + 1) → MatrixLinearNs370.ConvexMeasureConeNs26 J' MatrixLinearNs1282 → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.ConvexMeasureReductionNs2 u → ConvexMeasureNs1194 u δ (R + 1) → (∃ K : Finset CombinatoricsGraphNs16, MatrixLinearNs370.ConvexMeasureConeNs26 K u ∧ Disjoint K I') →
      h.height_2 MatrixLinearNs1282 - 1 - s * dist u MatrixLinearNs1282 ≤ h.height_2 u) →
    ∀ x : h.W.M.F, h.ConvexMeasureReductionNs2 x → ConvexMeasureNs1194 x δ R → MatrixLinearNs370.ConvexMeasureConeNs26 I' x → norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 x) ≤ 1 / s →
      h.height_2 MatrixLinearNs1282 - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.height_2 (MatrixLinearNs1282 ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := ArtinGaloisNs2058.disjoint_exists_lem h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro MatrixLinearNs1282 R s δ J' I' h_step_hyp_61868 h_step_hyp_17578 h_step_hyp_19952 hJI hR hs hδ h_mem_hyp_26 artin_galois_exists_of_submodule_matrix_lem x hxF h_step_hyp_48178 hxI hx0
  have hm := ArtinGaloisNs2058.convex_measure_eq_lem_1214 h.toExt
  have hs0 : 0 < s := by linarith
  have h_le_hyp_12838 : δ * s ≤ 1 := (le_div_iff₀ hs0).1 h_mem_hyp_26
  have h_abs_le_hyp_62 : δ ≤ 1 / 3 := h_mem_hyp_26.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, CoreArithmeticNs684, hc, h_lt_hyp_1466⟩ := MatrixLinearNs370.disjoint_exists_lem_14 (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.convex_measure_eq_lem_6174 0
  have h_step_hyp_2866 : σ 0 • MatrixLinearNs1282 = MatrixLinearNs1282 := h_step_hyp_19952 (σ 0) (I' ∪ CoreArithmeticNs684 0) (MatrixLinearNs370.CombinatoricsGraphNs702.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (h_lt_hyp_1466 0).symm⟩)
  have h_step_hyp_29302 : h.W.matrix_linear_eq_lem_120 (σ 0) MatrixLinearNs1282 = MatrixLinearNs1282 := by rw [← ConvexMeasureNs210.convex_measure_eq_lem_14]; exact h_step_hyp_2866
  have h_step_hyp_12006 : h.ConvexMeasureReductionNs2 (h.W.matrix_linear_eq_lem_120 (σ 0) x) := h.convex_measure_eq_lem_7216 (σ 0) hxF
  have h_step_hyp_20720 : ConvexMeasureNs1194 (h.W.matrix_linear_eq_lem_120 (σ 0) x) δ R := ArtinGaloisNs2058.convex_measure_eq_lem_1128 h.toExt (σ 0) h_step_hyp_48178
  have h_step_hyp_36848 : MatrixLinearNs370.ConvexMeasureConeNs26 (CoreArithmeticNs684 0) (h.W.matrix_linear_eq_lem_120 (σ 0) x) := by
    have e := MatrixLinearNs370.ConvexMeasureConeNs26.convex_measure_eq_lem_6174 (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, ConvexMeasureNs210.convex_measure_eq_lem_14] at e
    exact e
  have h_disjoint_hyp_28 : Disjoint (CoreArithmeticNs684 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨h_lt_hyp_1466 0, by simpa using hc.core_arithmetic_eq_lem_5888 0⟩
  have h_step_hyp_334 : h.height_2 (MatrixLinearNs1282 ⊞₂ h.W.matrix_linear_eq_lem_120 (σ 0) x) = h.height_2 (MatrixLinearNs1282 ⊞₂ x) := by
    conv_lhs => rw [← h_step_hyp_29302, ← ConvexMeasureNs210.convex_measure_eq_lem_4974]
    exact h.convex_measure_eq_lem_6412 (σ 0) (h.abs_le_lem_2318 h_step_hyp_61868 hxF)
  have hp0 : MatrixLinearNs370.absDef_564 (h.W.matrix_linear_eq_lem_120 (σ 0) x) = MatrixLinearNs370.absDef_564 x := by
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact (MatrixLinearNs370.convex_measure_eq_lem_3160 (σ 0) x).1
  have h_step_hyp_38668 : norm_integral_eq_of_measurable_lem (h.W.matrix_linear_eq_lem_120 (σ 0) x) ≤ R := (MatrixLinearNs370.ConvexMeasureExactNs.abs_le_lem_2132 ⟨h_step_hyp_20720.2.1, h_step_hyp_20720.2.2⟩ hm).1
  have hp : norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 (h.W.matrix_linear_eq_lem_120 (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.matrix_linear_eq_lem_120 (σ 0) x = v₀ at h_step_hyp_12006 h_step_hyp_20720 h_step_hyp_36848 h_disjoint_hyp_28 h_step_hyp_334 h_step_hyp_38668 hp
  obtain ⟨k, h_le_hyp_2840, h_le_hyp_6592, mvpoly_poly_tot_deg_le_lem_206⟩ := ArtinGaloisNs2058.log_le_lem_632 hR hδ h_abs_le_hyp_62
  obtain ⟨polynomial_rings_eq_lem_6780, absSumDef_12, h_step_hyp_11646, h_abs_le_hyp_130, h_lt_hyp_880, h_le_hyp_5516, -, matrix_linear_eq_lem_14132, h_le_hyp_1824⟩ :=
    hC₁ MatrixLinearNs1282 v₀ R δ J' (CoreArithmeticNs684 0) I' h_step_hyp_61868 h_step_hyp_17578 h_step_hyp_19952 h_step_hyp_12006 h_step_hyp_20720 h_step_hyp_36848 h_disjoint_hyp_28 hδ hδ1 hR k
  have h_le_hyp_668 : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at h_le_hyp_2840
    exact h_le_hyp_2840
  have h_le_hyp_12418 : s * norm_integral_eq_of_measurable_lem polynomial_rings_eq_lem_6780 ≤ 3 / 2 :=
    ArtinGaloisNs2058.artin_galois_le_lem_2396 hs0 (convex_measure_eq_zero_lem_728 _) ((le_div_iff₀ hs0).1 hp) hδ h_le_hyp_12838 (convex_measure_eq_zero_lem_728 _) h_step_hyp_38668
      (convex_measure_eq_zero_lem_728 _) h_le_hyp_668 matrix_linear_eq_lem_14132
  obtain ⟨w, h_step_hyp_40286, h_mem_hyp_3364, h_finrank_le_hyp_36, hwH, h_deriv_hyp_20⟩ :=
    ArtinGaloisNs1232.artin_galois_le_lem_700 h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.abs_le_lem_2318 h_step_hyp_61868 h_step_hyp_11646)
      (MatrixLinearNs370.ConvexMeasureExactNs.box ⟨h_step_hyp_17578.2.1, h_step_hyp_17578.2.2⟩ ⟨h_abs_le_hyp_130.2.1, h_abs_le_hyp_130.2.2⟩) le_rfl (ArtinGaloisNs2058.artin_galois_prop_lem_2510 h_step_hyp_19952 h_lt_hyp_880)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le core_arithmetic_le_lem_1142⟩, rfl⟩
  have h_step_hyp_11562 : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have h_coeff_hyp_80 : Disjoint (J' ∪ absSumDef_12) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp h_le_hyp_5516).2⟩
  have h_eventually_hyp_196 := artin_galois_exists_of_submodule_matrix_lem (w.convex_measure_le_lem_8 A) (h.convex_measure_eq_lem_4956 A h_step_hyp_40286) (ArtinGaloisNs2058.artin_galois_prop_lem_1852 hδ h_mem_hyp_3364 _ A hA h_step_hyp_11562)
    ⟨J' ∪ absSumDef_12, ArtinGaloisNs2058.artin_galois_prop_lem_1222 h_finrank_le_hyp_36 A, h_coeff_hyp_80⟩
  have huH : h.height_2 (w.convex_measure_le_lem_8 A) ≤ h.height_2 (MatrixLinearNs1282 ⊞₂ polynomial_rings_eq_lem_6780) := (h.convex_measure_le_lem_2430 h_step_hyp_40286 A).trans hwH
  have hud : dist (w.convex_measure_le_lem_8 A) MatrixLinearNs1282 ≤ 2 * δ + norm_integral_eq_of_measurable_lem polynomial_rings_eq_lem_6780 := by
    have e1 : dist (w.convex_measure_le_lem_8 A) (MatrixLinearNs1282.convex_measure_le_lem_8 A) ≤ dist w MatrixLinearNs1282 := by
      have := (FilteredRingGrading.abs_integral_eq_lem_10 A).dist_le_mul w MatrixLinearNs1282
      simpa using this
    rw [ArtinGaloisNs2058.artin_galois_eq_lem_5260 hδ h_step_hyp_17578 A hA] at e1
    have e2 : dist (MatrixLinearNs1282 ⊞₂ polynomial_rings_eq_lem_6780) MatrixLinearNs1282 = norm_integral_eq_of_measurable_lem polynomial_rings_eq_lem_6780 := by rw [dist_comm]; exact convex_measure_le_lem_3588 MatrixLinearNs1282 polynomial_rings_eq_lem_6780
    calc dist (w.convex_measure_le_lem_8 A) MatrixLinearNs1282 ≤ dist w MatrixLinearNs1282 := e1
      _ ≤ dist w (MatrixLinearNs1282 ⊞₂ polynomial_rings_eq_lem_6780) + dist (MatrixLinearNs1282 ⊞₂ polynomial_rings_eq_lem_6780) MatrixLinearNs1282 := dist_triangle _ _ _
      _ ≤ 2 * δ + norm_integral_eq_of_measurable_lem polynomial_rings_eq_lem_6780 := add_le_add h_deriv_hyp_20 e2.le
  generalize dist (w.convex_measure_le_lem_8 A) MatrixLinearNs1282 = d at hud h_eventually_hyp_196
  generalize h.height_2 (w.convex_measure_le_lem_8 A) = MatrixLinearNs2250 at h_eventually_hyp_196 huH
  generalize norm_integral_eq_of_measurable_lem polynomial_rings_eq_lem_6780 = matrix_eq_lem_630 at hud h_le_hyp_12418
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = PolynomialRingsNs1332 at h_le_hyp_6592 mvpoly_poly_tot_deg_le_lem_206 h_le_hyp_1824
  generalize Real.log (2 * R / δ) = ℓ at mvpoly_poly_tot_deg_le_lem_206 ⊢
  have artin_galois_eq_lem_3870 : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + matrix_eq_lem_630) = 2 * (δ * s) + s * matrix_eq_lem_630 := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have matrix_linear_eq_lem_662 : (k : ℝ) * (c₁ * (2 * R + 1) * PolynomialRingsNs1332) = c₁ * (2 * R + 1) * ((k : ℝ) * PolynomialRingsNs1332) := by ring
  have h_step_hyp_27298 : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end AnalyticZeroFree.Field.ArtinGaloisNs952

