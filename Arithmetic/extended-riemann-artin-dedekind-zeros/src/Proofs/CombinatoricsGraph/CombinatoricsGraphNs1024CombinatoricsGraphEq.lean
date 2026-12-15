module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CombinatoricsGraphNs1024

open ArtinDedekindLSeries.CutOutInWeight

open Classical

theorem combinatorics_graph_eq_lem_3442 {h β : ℝ} {r : ℕ} (hh : 0 < h) (b c : ℝ) (l : ℕ) (E : ℝ) :
    convexMeasureDef_574 h β r b c l (h * E) = convexMeasureDef_574 1 β r b c l E := by
  unfold convexMeasureDef_574 convexMeasureDef_756
  rw [show 7 / 5 * h * b = h * (7 / 5 * 1 * b) by ring, ← mul_min_of_nonneg _ _ hh.le,
    show 6 * (h * min (7 / 5 * 1 * b) E) - 3 * (7 / 5 * h) * b - 2 * (h * E) =
      h * (6 * min (7 / 5 * 1 * b) E - 3 * (7 / 5 * 1) * b - 2 * E) by ring,
    show ∀ X : ℝ, max 0 (h * X) = h * max 0 X from fun X => by
      rw [mul_max_of_nonneg _ _ hh.le, mul_zero]]
  rw [show ∀ X Y Z : ℝ, 3 * (7 / 5 * h) * X + h * Y * Z = h * (3 * (7 / 5 * 1) * X + Y * Z) from
      fun X Y Z => by ring,
    show 3 * (7 / 5 * h) * (convexMeasureDef_276 β r : ℝ) = h * (3 * (7 / 5 * 1) * convexMeasureDef_276 β r) by ring,
    mul_div_mul_left _ _ hh.ne']

theorem exp_iff_lem_14 {h η β : ℝ} (hh : 0 < h) (k : ℤ) : IsExpLePred8 h η β k ↔ IsExpLePred8 1 η β k := by
  simp only [IsExpLePred8, convexMeasureDef_756, polynomial_rings_eq_lem_5404, mul_one, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> nlinarith

theorem combinatorics_graph_le_lem_2658 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ}
    (hk : IsExpLePred8 h η β k) :
    0 < k ∧ 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 ∧ k < logDef_50 η := by
  rw [exp_iff_lem_14 hh] at hk
  simp only [IsExpLePred8, convexMeasureDef_756, polynomial_rings_eq_lem_5404, one_mul] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : (1.33 : ℝ) ≤ Real.exp (k * η) := by norm_num at h1 ⊢; linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 1.47 := by norm_num at h2 ⊢; linarith
  have core_arithmetic_exists_lem_758 : 0 < (k : ℝ) * η := by
    rw [← Real.one_lt_exp_iff]
    norm_num at e1; linarith
  have h_lt_hyp_660 : (0 : ℝ) < k := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  refine ⟨by exact_mod_cast h_lt_hyp_660, e1, e2, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num at e2; linarith
  unfold logDef_50
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem convex_measure_le_lem_3768 {h β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (μ : ℝ) {b b' : ℝ}
    (hb : b ≤ b') : convexMeasureDef_574 h β r b (r * b) l μ ≤ convexMeasureDef_574 h β r b' (r * b') l μ := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  unfold convexMeasureDef_574
  apply div_le_div_of_nonneg_right _ (by positivity)
  set a := convexMeasureDef_756 h
  have hab : a * b ≤ a * b' := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right _ hab
  have matrix_linear_eq_zero_lem_508 : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right h1, min_eq_right (h1.trans hab)]
      nlinarith
  have hg : |max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) - max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)|
      ≤ 3 * (a * (b' - b)) := by
    have habs := abs_max_sub_max_le_abs (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
      (6 * min (a * b) μ - 3 * a * b - 2 * μ) (0 : ℝ)
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at habs
    refine habs.trans ?_
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨hg1, hg2⟩ := abs_le.1 hg
  have hl' : (l : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hl
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (sub_nonneg.2 hb)
  set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  set M' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
  rcases le_total 0 ((convexMeasureDef_68 β r : ℝ) / 2 - l) with hs | hs
  · have := mul_nonneg (by linarith : 0 ≤ M' - M + 3 * (a * (b' - b))) hs
    have := mul_nonneg hd (by positivity : (0 : ℝ) ≤ r + l)
    nlinarith
  · have := mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (M' - M)) (neg_nonneg.2 hs)
    have := mul_nonneg hd (by linarith : (0 : ℝ) ≤ r + convexMeasureDef_68 β r - l + r)
    nlinarith

theorem core_arithmetic_eq_lem_9576 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (k : ℤ) :
    Antitone fun ν => CoreArithmeticNs3006 h η β r l ν k := by
  intro ν ν' hνν'
  simp only [CoreArithmeticNs3006]
  split_ifs with hI
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply convex_measure_le_lem_3768 hh hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hνν') (Nat.cast_nonneg _)
  · exact le_rfl

theorem convex_measure_le_lem_4310 {β : ℝ} (h_lt_hyp_2202 : β ≤ 4) (r : ℕ) : 0 ≤ IsNormLtPred4 β r := by
  unfold IsNormLtPred4
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem core_arithmetic_eq_zero_lem_484 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (h_lt_hyp_2202 : β ≤ 4) (l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : CoreArithmeticNs3006 h η β r l ν k = 0 := by
  simp only [CoreArithmeticNs3006]
  split_ifs with hI
  · rw [Real.toNNReal_eq_zero]
    have hθ := convex_measure_le_lem_4310 h_lt_hyp_2202 r
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h0 : convexMeasureDef_276 β 0 = 0 := by simp [convexMeasureDef_276, convexMeasureDef_68]
      simpa [convexMeasureDef_574, h0] using hθ
    · have hμ : 0 < polynomial_rings_eq_lem_5404 h η k := by unfold polynomial_rings_eq_lem_5404; positivity
      have hb : max 0 (1 - (ν : ℝ) /     r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (by   exact_mod_cast hr)]
        exact_mod_cast hν
      rw [hb]
      have hz : convexMeasureDef_574 h β r 0 (r * 0) l (polynomial_rings_eq_lem_5404 h η k) = 0 := by
        unfold convexMeasureDef_574
        simp only [mul_zero, zero_div,   add_zero, min_eq_left hμ.le, zero_sub]
        rw [max_eq_left (by linarith)]
        simp
      linarith
  · rfl

theorem core_arithmetic_le_lem_6430 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (h_le_hyp_13660 : β ≤ 3) (hr : 1 ≤ r)
    (l ν : ℕ) (k : ℤ) : CoreArithmeticNs3006 h η β r l ν k ≤ 1 := by
  simp only [CoreArithmeticNs3006]
  split_ifs with hI
  · rw [Real.toNNReal_le_one]
    have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
    have hμ : 0 < polynomial_rings_eq_lem_5404 h η k := by unfold polynomial_rings_eq_lem_5404; positivity
    have h_step_hyp_23764 : polynomial_rings_eq_lem_5404 h η k ≤ convexMeasureDef_756 h * (1 + β) := hI.2
    have hρ : (0 : ℝ) < convexMeasureDef_276 β r := by
      unfold convexMeasureDef_276; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast; positivity
    set a := convexMeasureDef_756 h
    set μ := polynomial_rings_eq_lem_5404 h η k
    set b := max 0 (1 - (ν : ℝ) / r)
    have polynomial_rings_eq_lem_496 : 0 ≤ b := le_max_left _ _
    have hb1 : b ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ (ν : ℝ) / r := by positivity
      linarith)
    have hA : 0 < 3 * a * convexMeasureDef_276 β r := by positivity
    have h_step_hyp_13372 : IsNormLtPred4 β r * (3 * a * convexMeasureDef_276 β r) = (2 - β / 2) * convexMeasureDef_68 β r * a := by
      unfold IsNormLtPred4; field_simp
    set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
    have prop_fld_1538 : 0 ≤ M := le_max_left _ _
    have h_le_hyp_694 : M ≤ μ := by
      apply max_le hμ.le
      rcases le_total (a * b) μ with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith
    have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hr' : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
    have h_eq_hyp_2206 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1 : M * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤ M * ((convexMeasureDef_68 β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) prop_fld_1538
    have h2 : M * ((convexMeasureDef_68 β r : ℝ) / 2) ≤ μ * ((convexMeasureDef_68 β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h_le_hyp_694 (by positivity)
    have h3 : μ * ((convexMeasureDef_68 β r : ℝ) / 2) ≤ a * (1 + β) * ((convexMeasureDef_68 β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h_step_hyp_23764 (by positivity)
    have h4 : 3 * a * (r * b + convexMeasureDef_68 β r * b / 2) ≤ 3 * a * (r + convexMeasureDef_68 β r / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h5 : 0 ≤ (3 - β) * (a * convexMeasureDef_68 β r) := mul_nonneg (by linarith) (by positivity)
    have core_arithmetic_eq_lem_23628 : 0 ≤ a * r := by positivity
    unfold convexMeasureDef_574
    rw [sub_le_iff_le_add, div_le_iff₀ hA, add_mul, h_step_hyp_13372]
    unfold convexMeasureDef_276
    push_cast
    nlinarith
  · exact zero_le_one

theorem card_iff_lem_22 {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (coeff_ne_zero_of_val_lem : CoreArithmeticNs3006 h η β r l ν k ≠ 0) : IsExpLePred8 h η β k := by
  by_contra hI
  exact coeff_ne_zero_of_val_lem (by simp [CoreArithmeticNs3006, hI])

theorem card_iff_lem_36 {r : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (h_step_hyp_8128 : ∀ ν ν', ν' ≤ ν → p ν → p ν') (hlt : ∀ ν, p ν → ν < r) (ν : ℕ) :
    p ν ↔ ν < ((Finset.range r).filter p).card := by
  constructor
  · intro hc
    have hsub : Finset.range (ν + 1) ⊆ (Finset.range r).filter p := by
      intro ν' hν'
      rw [Finset.mem_range] at hν'
      have := h_step_hyp_8128 ν ν' (Nat.lt_succ_iff.1 hν') hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt _ this), this⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hν
    by_contra hc
    have hsub : (Finset.range r).filter p ⊆ Finset.range ν := by
      intro ν' hν'
      rw [Finset.mem_range]
      by_contra IsSumExistsPred28
      exact hc (h_step_hyp_8128 ν' ν (not_lt.1 IsSumExistsPred28) (Finset.mem_filter.1 hν').2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega


end ArtinDedekindLSeries.CombinatoricsGraphNs1024
