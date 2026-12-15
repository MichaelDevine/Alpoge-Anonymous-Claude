module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure534

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open AnalyticZeroFree.WittSubspaceNs8

def IsConvexMeasureLePred10 (m : ℕ) : ℝ := convexMeasureDef_900 (convexMeasureDef_534 m) / (96 * logDef_4 (convexMeasureDef_534 m))

private theorem convex_measure_le_lem_3910 {m : ℕ} (hm : 12 ≤ m) :
    12 ≤ convexMeasureDef_900 (convexMeasureDef_534 m) ∧ convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m ∧ 3 * m ≤ 4 * convexMeasureDef_900 (convexMeasureDef_534 m) := by
  unfold convexMeasureDef_900 convexMeasureDef_534
  omega

private theorem log_le_lem_1262 {m : ℕ} (hm : 12 ≤ m) : 1 < Real.log (convexMeasureDef_900 (convexMeasureDef_534 m)) := by
  have h12 : (12 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by exact_mod_cast (convex_measure_le_lem_3910 hm).1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

private theorem convex_measure_le_lem_1282 {m : ℕ} (hm : 12 ≤ m) : 1 ≤ logDef_4 (convexMeasureDef_534 m) := by
  unfold logDef_4
  linarith [log_le_lem_1262 hm]

private theorem convex_measure_le_lem_3248 {m : ℕ} (hm : 12 ≤ m) : 0 ≤ IsConvexMeasureLePred10 m := by
  unfold IsConvexMeasureLePred10
  have := convex_measure_le_lem_1282 hm
  positivity

private theorem convex_measure_le_lem_3044 (B₁ : ℕ) (c μ : ℝ) (hB : 1 ≤ convexMeasureDef_900 B₁) :
    artinGaloisDef_40 B₁ c μ ≤ convexMeasureDef_900 B₁ := by
  unfold artinGaloisDef_40 IsCardLtPred16
  refine max_le hB ?_
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private theorem sum_mem_lem_652 (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem convex_measure_le_lem_2250 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ convexMeasureDef_534 m := by
  unfold convexMeasureDef_534; omega

private theorem convex_measure_le_lem_924 {m : ℕ} (hm : 12 ≤ m) :
    (2 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) ∧ (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by
  have h1 : 2 ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by unfold convexMeasureDef_900 convexMeasureDef_534; omega
  have h2 : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m := by unfold convexMeasureDef_900 convexMeasureDef_534; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem convex_measure_lt_lem_138 {m : ℕ} (hm : 12 ≤ m) : 1 < logDef_4 (convexMeasureDef_534 m) := by
  unfold logDef_4
  have h2 := (convex_measure_le_lem_924 hm).1
  have hl : Real.log 2 ≤ Real.log (convexMeasureDef_900 (convexMeasureDef_534 m)) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

private theorem convex_measure_not_lem_4 (g : CoreArithmeticNs2422) {x : ℝ} {i j : ℕ} (hij : i < j) (hi : x ∈ g.absDef_114 i)
    (hj : x ∈ g.absDef_114 j) : False := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi hj
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) g.val_fld_6058.le
  have h2 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) g.val_fld_5168.le
  linarith [hi.2, hj.1]

private theorem sum_le_lem_514 (g : CoreArithmeticNs2422) {x C : ℝ} (hC : 0 ≤ C) (S : ℕ → ℝ)
    (hS : ∀ i < g.K, x ∈ g.absDef_114 i → S i ≤ C) :
    ∑ i ∈ Finset.range g.K, S i * (g.absDef_114 i).indicator 1 x ≤ C := by
  by_cases hex : ∃ i ∈ Finset.range g.K, x ∈ g.absDef_114 i
  · obtain ⟨i, hi, hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hS i (Finset.mem_range.1 hi) hx
    · intro j _ hji
      have hxj : x ∉ g.absDef_114 j := by
        intro hxj
        rcases lt_or_gt_of_ne hji with h' | h'
        · exact convex_measure_not_lem_4 g h' hxj hx
        · exact convex_measure_not_lem_4 g h' hx hxj
      rw [Set.indicator_of_notMem hxj, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact hC
    · intro i hi
      rw [Set.indicator_of_notMem (hex i hi), mul_zero]

variable {g : CoreArithmeticNs2422} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ} (h : ExpStruct32 g L m A k wd r iA artinGaloisDef_970)
include h

theorem log_le_lem_1580 : (m : ℝ) / (2000 * Real.log m) ≤ IsConvexMeasureLePred10 m ∧ IsConvexMeasureLePred10 m ≤ m := by
  have hm := h.m_ge
  obtain ⟨h12, hle, complex_analytic_lt_lem_12⟩ := convex_measure_le_lem_3910 hm
  have h_le_hyp_12716 : (12 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by exact_mod_cast h12
  have h_step_hyp_59764 : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by exact_mod_cast hle
  have h_step_hyp_47122 : 3 * (m : ℝ) ≤ 4 * convexMeasureDef_900 (convexMeasureDef_534 m) := by exact_mod_cast complex_analytic_lt_lem_12
  have val_fld_5668 := log_le_lem_1262 hm
  have h_le_hyp_10150 : Real.log (convexMeasureDef_900 (convexMeasureDef_534 m)) ≤ Real.log m := Real.log_le_log (by linarith) h_step_hyp_59764
  have hm0 : (0 : ℝ) < m := by linarith
  unfold IsConvexMeasureLePred10 logDef_4
  constructor
  · have h_log_le_hyp_546 : 0 < Real.log m := by linarith
    rw [div_le_div_iff₀ (by positivity)  (by positivity)]
    have h1 : (m : ℝ) * (96 * (6 * Real.log (convexMeasureDef_900 (convexMeasureDef_534 m)))) ≤
        m * (96 * (6 * Real.log m)) :=   by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_47122 (by linarith : (0 : ℝ) ≤ Real.log m)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem sum_le_lem_1136 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.convexMeasureDef_266 L ≤ μ) :
    A * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, convexMeasureDef_184 m A wd (r α) a (r α * μ) := by
  have hm := h.m_ge
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h.combinatorics_graph_lt_lem_578
  have h_le_hyp_14552 : (m : ℝ) ≤ A := by exact_mod_cast h.prop_fld_2158
  have h_deriv_hyp_20 := h.sqrt_lt_lem_10
  have hr := h.submodule_exists_lem_2 α hα
  have hr0 : r α ≠ 0 := by have := hr.1; intro h0; rw [h0] at this; norm_num at this
  have hj : 0 < g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32; exact mul_pos g.val_fld_5168 (Real.exp_pos _)
  have hy : 0 < μ / wd := div_pos (by linarith) h_deriv_hyp_20
  have hB := convex_measure_le_lem_2250 hm
  have hM := convex_measure_le_lem_924 hm
  have h_step_hyp_61992 := convex_measure_lt_lem_138 hm
  have h_step_hyp_60522 := abs_sum_le_lem_52 (B₁ := convexMeasureDef_534 m) (A := A) hB (by have := h.combinatorics_graph_lt_lem_578; omega) hy
  set M : ℝ := (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) with h_step_hyp_22732
  set Ω : ℝ := logDef_4 (convexMeasureDef_534 m) with h_step_hyp_61076
  set G : ℝ := convexMeasureDef_168 (μ / wd) with h_step_hyp_17858
  have h_abs_hyp_36 : ∀ a, convexMeasureDef_184 m A wd (r α) a (r α * μ) =
      depth (convexMeasureDef_900 (convexMeasureDef_534 m)) (IsAbsSumLePred4 (convexMeasureDef_534 m) A (a + 1)) (μ / wd) / (μ / wd) := by
    intro a
    unfold convexMeasureDef_184
    rw [mul_div_mul_left μ wd hr0]
  simp_rw [h_abs_hyp_36]
  rw [sum_mem_lem_652 (fun a => depth (convexMeasureDef_900 (convexMeasureDef_534 m)) (IsAbsSumLePred4 (convexMeasureDef_534 m) A a) (μ / wd) / (μ / wd)) A]
  set S : ℝ := ∑ a ∈ Finset.Icc 1 A,
    depth (convexMeasureDef_900 (convexMeasureDef_534 m)) (IsAbsSumLePred4 (convexMeasureDef_534 m) A a) (μ / wd) / (μ / wd) with h_step_hyp_43226
  have artin_galois_exists_of_submodule_matrix_lem : (1 + M * Ω / A) * min 1 (1 / (μ / wd)) ≤ 1 + M * Ω / A :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h1 : M / 96 * G - (1 + M * Ω / A) ≤ Ω / A * S := by
    have := (abs_le.mp (h_step_hyp_60522.trans artin_galois_exists_of_submodule_matrix_lem)).1
    linarith
  have h_ne_zero_hyp_572 : 0 < Ω := by linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) < A := by linarith
  have h_eq_hyp_5608 : (A : ℝ) / Ω ≤ A := div_le_self h_ne_zero_hyp_1368.le h_step_hyp_61992.le
  have key : (A : ℝ) * (M / (96 * Ω)) * G - A / Ω - M = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := by
    field_simp
    ring
  have core_arithmetic_eq_of_matrix_lem_356 : S = (A / Ω) * (Ω / A * S) := by field_simp
  have hk : IsConvexMeasureLePred10 m = M / (96 * Ω) := rfl
  rw [hk]
  calc (A : ℝ) * (M / (96 * Ω)) * G - 100 * A ≤ A * (M / (96 * Ω)) * G - A / Ω - M := by linarith
    _ = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := key
    _ ≤ (A / Ω) * (Ω / A * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S := core_arithmetic_eq_of_matrix_lem_356.symm

theorem sum_le_lem_480 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.convexMeasureDef_266 L ≤ μ) :
    ∑ a ∈ Finset.range A, (convexMeasureDef_330 h α a hα).IsSumLePred6 (r α * μ) ≤
      A * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) + 100 * A := by
  classical
  set B₁ := convexMeasureDef_534 m with h_step_hyp_23372
  have hm := h.m_ge
  have hB₁ : 2 ≤ B₁ := by simp only [h_step_hyp_23372, convexMeasureDef_534]; omega
  have hmw : convexMeasureDef_900 B₁ ≤ m := by simp only [h_step_hyp_23372, convexMeasureDef_534, convexMeasureDef_900]; omega
  have h_le_hyp_1570 : 12 ≤ convexMeasureDef_900 B₁ := by simp only [h_step_hyp_23372, convexMeasureDef_534, convexMeasureDef_900]; omega
  have h_eq_hyp_822 : convexMeasureDef_900 B₁ ≤ A := hmw.trans h.prop_fld_2158
  have h_step_hyp_14296 : 1 ≤ logDef_4 B₁ := by
    unfold logDef_4
    have h12 : (12 : ℝ) ≤ convexMeasureDef_900 B₁ := by exact_mod_cast h_le_hyp_1570
    have he : Real.exp 1 ≤ convexMeasureDef_900 B₁ := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have h_step_hyp_61992 : 0 < logDef_4 B₁ := by linarith
  have hr := h.submodule_exists_lem_2 α hα
  have h_finrank_lt_hyp_28 : 0 < r α := by linarith [hr.1]
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have prop_fld_236 : g.β ≤ g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
    have : 1 ≤ Real.exp (L * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  have h_lt_hyp_1674 : 0 < μ := by linarith
  have hxj : g.convexMeasureDef_266 L < r α * μ := by nlinarith [hr.1]
  have h_step_hyp_21112 : ¬ r α * μ ≤ g.β := by linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) < A := by exact_mod_cast h.combinatorics_graph_lt_lem_578
  have h_deriv_hyp_20 := h.sqrt_lt_lem_10
  have hypos : 0 < μ / wd := div_pos h_lt_hyp_1674 h_deriv_hyp_20
  have h_ne_zero_hyp_1506 : 0 ≤ convexMeasureDef_168 (μ / wd) := core_arithmetic_le_lem_5242 hypos
  have val_fld_2790 : convexMeasureDef_168 (μ / wd) ≤ 4 := mono_abs_le_lem_26 hypos
  have h_ne_zero_hyp_428 : (0 : ℝ) ≤ convexMeasureDef_900 B₁ := Nat.cast_nonneg _
  have h_step_hyp_31482 : IsConvexMeasureLePred10 m = convexMeasureDef_900 B₁ / (96 * logDef_4 B₁) := rfl
  have h_le_hyp_5262 : 0 ≤ IsConvexMeasureLePred10 m := by rw [h_step_hyp_31482]; positivity
  have h_card_le_hyp_188 : IsConvexMeasureLePred10 m ≤ m / 96 := by
    rw [h_step_hyp_31482]
    have h_le_hyp_12910 : (convexMeasureDef_900 B₁ : ℝ) ≤ m := by exact_mod_cast hmw
    calc (convexMeasureDef_900 B₁ : ℝ) / (96 * logDef_4 B₁) ≤ convexMeasureDef_900 B₁ / 96 :=
          div_le_div_of_nonneg_left h_ne_zero_hyp_428 (by norm_num) (by linarith)
      _ ≤ m / 96 := by linarith
  have val_fld_5594 : 0 ≤ A * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) + 100 * A := by positivity
  simp only [TowerConstants.IsSumLePred6, h_step_hyp_21112, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine sum_le_lem_514 g val_fld_5594 _ ?_
  intro i _ hxi
  have h_step_hyp_50174 := hxi
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h_step_hyp_50174
  have h_eq_hyp_4546 : L ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : ((i : ℝ) + 1) * g.η ≤ L * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hη.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hβ.le
    unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32 at hxj
    linarith [h_step_hyp_50174.2]
  have hft : ∀ a, ((convexMeasureDef_330 h α a hα).scheme_eq_lem_284 i : ℝ) = primeDef_182 g L m A k wd (r α) (artinGaloisDef_970 α) a i :=
    fun a => rfl
  simp only [hft, primeDef_182, not_lt.2 h_eq_hyp_4546, ↓reduceIte, ← h_step_hyp_23372]
  by_cases core_arithmetic_le_of_exp_norm_lem : i < artinGaloisDef_970 α
  · simp only [core_arithmetic_le_of_exp_norm_lem, ↓reduceIte]
    set yi := g.β * Real.exp (i * g.η) / (r α * wd) with hyi
    have hrw : 0 < r α * wd := mul_pos h_finrank_lt_hyp_28 h_deriv_hyp_20
    have h_lt_hyp_1210 : 0 < yi := div_pos (mul_pos hβ (Real.exp_pos _)) hrw
    have polynomial_rings_eq_lem_3176 : μ / wd = r α * μ / (r α * wd) := (mul_div_mul_left μ wd h_finrank_lt_hyp_28.ne').symm
    have h_le_hyp_10884 : yi ≤ μ / wd := by
      rw [polynomial_rings_eq_lem_3176]; exact div_le_div_of_nonneg_right h_step_hyp_50174.1.le hrw.le
    have tensor_liouville_le_lem_80 : μ / wd ≤ Real.exp g.η * yi := by
      rw [polynomial_rings_eq_lem_3176, hyi, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp g.η) g.β, mul_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hrw.le
      have : (i : ℝ) * g.η + g.η = ((i : ℝ) + 1) * g.η := by ring
      rw [add_comm, this]; exact h_step_hyp_50174.2
    have hmono := core_arithmetic_le_of_mono_lem_4 h_le_hyp_10884
    simp only at hmono
    have h_step_hyp_31806 : convexMeasureDef_168 yi ≤ Real.exp g.η * convexMeasureDef_168 (μ / wd) := by
      have h3 : μ / wd * convexMeasureDef_168 (μ / wd) ≤ Real.exp g.η * yi * convexMeasureDef_168 (μ / wd) :=
        mul_le_mul_of_nonneg_right tensor_liouville_le_lem_80 h_ne_zero_hyp_1506
      have h4 : yi * convexMeasureDef_168 yi ≤ yi * (Real.exp g.η * convexMeasureDef_168 (μ / wd)) := by nlinarith
      exact le_of_mul_le_mul_left h4 h_lt_hyp_1210
    have matrix_linear_eq_lem_5150 : Real.exp g.η - 1 ≤ 2 * g.η := by
      have := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.prop_fld_1322])
      rw [abs_of_pos hη] at this
      exact (le_abs_self _).trans this
    have h_le_hyp_3406 : convexMeasureDef_168 yi ≤ convexMeasureDef_168 (μ / wd) + 8 * g.η := by
      have : (Real.exp g.η - 1) * convexMeasureDef_168 (μ / wd) ≤ (2 * g.η) * 4 :=
        mul_le_mul matrix_linear_eq_lem_5150 val_fld_2790 h_ne_zero_hyp_1506 (by linarith)
      nlinarith
    rw [sum_mem_lem_652 (fun a => (artinGaloisDef_40 B₁ (IsAbsSumLePred4 B₁ A a) yi : ℝ)) A]
    have hk := (abs_le.1 (abs_sum_le_lem_88 hB₁ h_eq_hyp_822 h_lt_hyp_1210)).2
    set S := ∑ a ∈ Finset.Icc 1 A, (artinGaloisDef_40 B₁ (IsAbsSumLePred4 B₁ A a) yi : ℝ) with hS
    have hS1 : S ≤ A / logDef_4 B₁ *
        (convexMeasureDef_900 B₁ / 96 * convexMeasureDef_168 yi + 7 * logDef_4 B₁ + 1) := by
      have e : S = A / logDef_4 B₁ * (logDef_4 B₁ / A * S) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : A / logDef_4 B₁ * (convexMeasureDef_900 B₁ / 96 * convexMeasureDef_168 yi + 7 * logDef_4 B₁ + 1) =
        A * IsConvexMeasureLePred10 m * convexMeasureDef_168 yi + 7 * A + A / logDef_4 B₁ := by
      rw [h_step_hyp_31482]; field_simp
    have e2 : (A : ℝ) / logDef_4 B₁ ≤ A := div_le_self h_ne_zero_hyp_1368.le h_step_hyp_14296
    have matrix_linear_eq_lem_662 : IsConvexMeasureLePred10 m * (8 * g.η) ≤ 1 := by
      have := h.prop_fld_1126
      calc IsConvexMeasureLePred10 m * (8 * g.η) ≤ m / 96 * (8 * g.η) :=
            mul_le_mul_of_nonneg_right h_card_le_hyp_188 (by linarith)
        _ ≤ 1 := by nlinarith
    have matrix_linear_eq_lem_8308 : A * IsConvexMeasureLePred10 m * convexMeasureDef_168 yi ≤
        A * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) + A * (IsConvexMeasureLePred10 m * (8 * g.η)) := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_3406 (mul_nonneg h_ne_zero_hyp_1368.le h_le_hyp_5262)
      linarith
    have core_arithmetic_eq_lem_18972 : A * (IsConvexMeasureLePred10 m * (8 * g.η)) ≤ A * 1 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 h_ne_zero_hyp_1368.le
    linarith
  · simp only [core_arithmetic_le_of_exp_norm_lem, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
    exact val_fld_5594

theorem sum_le_lem_1194 : ∑ a ∈ Finset.range A, (convexMeasureDef_130 m A k a : ℝ) ≤ 4 * A * IsConvexMeasureLePred10 m + 100 * A := by
  have hm := h.m_ge
  obtain ⟨h12, hle, -⟩ := convex_measure_le_lem_3910 hm
  have hB : 2 ≤ convexMeasureDef_534 m := by unfold convexMeasureDef_534; omega
  have h_step_hyp_45492 : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ A := hle.trans h.prop_fld_2158
  have h_step_hyp_37130 : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ A := by exact_mod_cast h_step_hyp_45492
  have h_step_hyp_61992 := convex_measure_le_lem_1282 hm
  have hκ := convex_measure_le_lem_3248 hm
  have h_ne_zero_hyp_1368 : (0 : ℝ) < A := by exact_mod_cast h.combinatorics_graph_lt_lem_578
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  set μs : ℝ := 1 / (2 * (k : ℝ)) with h_step_hyp_32618
  have hμs : 0 < μs := by positivity
  set f : ℕ → ℝ := fun a => (artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A a) μs : ℝ) with hf
  have hsplit : ∑ a ∈ Finset.range A, (convexMeasureDef_130 m A k a : ℝ) ≤ f 0 + ∑ a ∈ Finset.Icc 1 A, f a := by
    have hsub : Finset.range A ⊆ insert 0 (Finset.Icc 1 A) := by
      intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    calc ∑ a ∈ Finset.range A, (convexMeasureDef_130 m A k a : ℝ) = ∑ a ∈ Finset.range A, f a := by
          simp only [hf, convexMeasureDef_130, h_step_hyp_32618]
      _ ≤ ∑ a ∈ insert 0 (Finset.Icc 1 A), f a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = f 0 + ∑ a ∈ Finset.Icc 1 A, f a := Finset.sum_insert (by simp)
  have core_arithmetic_eq_zero_lem_46 : f 0 ≤ A := by
    have := convex_measure_le_lem_3044 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) A 0) μs (by omega)
    have h' : (f 0 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by simp only [hf]; exact_mod_cast this
    linarith
  have key := abs_sum_le_lem_88 hB h_step_hyp_45492 hμs
  have hG := mono_abs_le_lem_26 hμs
  set S := ∑ a ∈ Finset.Icc 1 A, f a with hS
  set Ω := logDef_4 (convexMeasureDef_534 m) with h_step_hyp_61076
  have h_ne_zero_hyp_572 : 0 < Ω := by linarith
  have h_step_hyp_19300 : Ω / A * S ≤ convexMeasureDef_900 (convexMeasureDef_534 m) / 96 * convexMeasureDef_168 μs + 7 * Ω + 1 := by
    have := (abs_le.mp key).2
    simp only [hS, hf]
    linarith
  have h_le_hyp_13786 : S ≤ A * IsConvexMeasureLePred10 m * convexMeasureDef_168 μs + 7 * A + A / Ω := by
    have e1 : S = A / Ω * (Ω / A * S) := by field_simp
    have e2 : A / Ω * (convexMeasureDef_900 (convexMeasureDef_534 m) / 96 * convexMeasureDef_168 μs + 7 * Ω + 1) =
        A * IsConvexMeasureLePred10 m * convexMeasureDef_168 μs + 7 * A + A / Ω := by
      unfold IsConvexMeasureLePred10
      rw [← h_step_hyp_61076]
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left h_step_hyp_19300 (by positivity)
  have h_eq_hyp_5608 : (A : ℝ) / Ω ≤ A := div_le_self h_ne_zero_hyp_1368.le h_step_hyp_61992
  have h_le_hyp_14424 : (A : ℝ) * IsConvexMeasureLePred10 m * convexMeasureDef_168 μs ≤ A * IsConvexMeasureLePred10 m * 4 :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

end AnalyticZeroFree
