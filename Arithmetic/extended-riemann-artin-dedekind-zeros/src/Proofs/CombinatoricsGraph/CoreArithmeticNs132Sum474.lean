module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Proofs.CoreArithmetic.CoreArithmeticNs3870AbsSumLe

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs132

def sumDef_474 (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, f k

def matrixDetDef (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, μ i * ((sumDef_474 f (i + 1) - max j (sumDef_474 f i) : ℕ) : ℝ)

def combinatoricsGraphDef_84 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  matrixDetDef h f μ (sumDef_474 f (i + 1)) + (sumDef_474 f (i + 1) : ℝ) * μ i

def tangent_2 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i)

variable {h : ℕ} {f : ℕ → ℕ} {μ : ℕ → ℝ}

theorem mono_eq_lem_30 (i : ℕ) : sumDef_474 f (i + 1) = sumDef_474 f i + f i := Finset.sum_range_succ _ _

theorem mono_exists_lem_8 : Monotone (sumDef_474 f) :=
  monotone_nat_of_le_succ fun n => by rw [mono_eq_lem_30]; omega

theorem sum_exists_lem_156 {n k : ℕ} (hk : k < sumDef_474 f n) : ∃ i < n, sumDef_474 f i ≤ k ∧ k < sumDef_474 f (i + 1) := by
  induction n with
  | zero => simp [sumDef_474] at hk
  | succ n ih =>
    by_cases hk' : k < sumDef_474 f n
    · obtain ⟨i, hi, h1, h2⟩ := ih hk'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hk⟩

private theorem combinatorics_graph_le_lem_2952 (a b j : ℕ) :
    b - max j a = b - max (j + 1) a + (if a ≤ j ∧ j < b then 1 else 0) := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private theorem sum_le_lem_144 (j : ℕ) :
    matrixDetDef h f μ j - matrixDetDef h f μ (j + 1) =
      ∑ k ∈ Finset.range h, μ k * (if sumDef_474 f k ≤ j ∧ j < sumDef_474 f (k + 1) then 1 else 0) := by
  unfold matrixDetDef
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [combinatorics_graph_le_lem_2952 (sumDef_474 f k) (sumDef_474 f (k + 1)) j]
  push_cast; ring

theorem combinatorics_graph_eq_lem_2556 {i j : ℕ} (hi : i < h) (hj : sumDef_474 f i ≤ j) (hj' : j < sumDef_474 f (i + 1)) :
    matrixDetDef h f μ j - matrixDetDef h f μ (j + 1) = μ i := by
  rw [sum_le_lem_144, Finset.sum_eq_single i]
  · rw [if_pos ⟨hj, hj'⟩, mul_one]
  · intro k _ hki
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have := mono_exists_lem_8 (f := f) (show k + 1 ≤ i by omega); omega
    · have := mono_exists_lem_8 (f := f) (show i + 1 ≤ k by omega); omega
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem combinatorics_graph_eq_zero_lem_254 {j : ℕ} (hj : sumDef_474 f h ≤ j) : matrixDetDef h f μ j = 0 := by
  unfold matrixDetDef
  refine Finset.sum_eq_zero fun i hi => ?_
  have := mono_exists_lem_8 (f := f) (show i + 1 ≤ h from Finset.mem_range.1 hi)
  rw [Nat.sub_eq_zero_of_le (le_trans (le_trans this hj) (le_max_left _ _)), Nat.cast_zero, mul_zero]

theorem matrix_linear_ne_zero_lem_820 : matrixDetDef h f μ 0 = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := by
  unfold matrixDetDef
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (Nat.zero_le _), mono_eq_lem_30, Nat.add_sub_cancel_left]
  ring

theorem combinatorics_graph_le_lem_702 (hμ : ∀ i < h, 0 ≤ μ i) (j : ℕ) : 0 ≤ matrixDetDef h f μ j := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)

theorem combinatorics_graph_le_lem_2102 (hμ : ∀ i < h, 0 ≤ μ i) : Antitone (matrixDetDef h f μ) := by
  intro a b hab
  unfold matrixDetDef
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i (Finset.mem_range.1 hi))
  exact_mod_cast Nat.sub_le_sub_left (max_le_max hab le_rfl) _

theorem combinatorics_graph_le_lem_1512 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {j k : ℕ} (hjk : j ≤ k) :
    matrixDetDef h f μ k - matrixDetDef h f μ (k + 1) ≤ matrixDetDef h f μ j - matrixDetDef h f μ (j + 1) := by
  by_cases hk : sumDef_474 f h ≤ k
  · rw [combinatorics_graph_eq_zero_lem_254 hk, combinatorics_graph_eq_zero_lem_254 (show sumDef_474 f h ≤ k + 1 by omega), sub_zero]
    exact sub_nonneg.2 (combinatorics_graph_le_lem_2102 hμ (Nat.le_succ j))
  · push_neg at hk
    obtain ⟨b, hb, hb1, hb2⟩ := sum_exists_lem_156 hk
    obtain ⟨a, ha, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := sum_exists_lem_156 (lt_of_le_of_lt hjk hk)
    rw [combinatorics_graph_eq_lem_2556 hb hb1 hb2, combinatorics_graph_eq_lem_2556 ha polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406]
    apply hanti a b _ hb
    by_contra hc
    have := mono_exists_lem_8 (f := f) (show b + 1 ≤ a by omega)
    omega

theorem combinatorics_graph_le_lem_1314 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i) (j : ℕ) :
    matrixDetDef h f μ j ≤ (sumDef_474 f h : ℝ) * μ 0 := by
  calc matrixDetDef h f μ j ≤ matrixDetDef h f μ 0 := combinatorics_graph_le_lem_2102 hμ (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := matrix_linear_ne_zero_lem_820
    _ ≤ ∑ i ∈ Finset.range h, (f i : ℝ) * μ 0 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hanti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (sumDef_474 f h : ℝ) * μ 0 := by unfold sumDef_474; rw [Nat.cast_sum, Finset.sum_mul]

theorem combinatorics_graph_eq_lem_6058 {i j : ℕ} (hi : i < h) (hj : sumDef_474 f i ≤ j) (hj' : j ≤ sumDef_474 f (i + 1)) :
    matrixDetDef h f μ j = combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i := by
  have key : ∀ d j, j + d = sumDef_474 f (i + 1) → sumDef_474 f i ≤ j →
      matrixDetDef h f μ j = matrixDetDef h f μ (sumDef_474 f (i + 1)) + (d : ℝ) * μ i := by
    intro d; induction d with
    | zero => intro j hj _; rw [← hj]; simp
    | succ d ih =>
      intro j hj hj0
      have hs := combinatorics_graph_eq_lem_2556 (μ := μ) hi hj0 (show j < sumDef_474 f (i + 1) by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 : matrixDetDef h f μ j = matrixDetDef h f μ (j + 1) + μ i := by linarith
      rw [h2, h1]
      push_cast
      ring
  rw [key (sumDef_474 f (i + 1) - j) j (by omega) hj]
  unfold combinatoricsGraphDef_84; rw [Nat.cast_sub hj']; ring

private theorem combinatorics_graph_le_lem_2956 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : sumDef_474 f (i + 1) ≤ j) :
    matrixDetDef h f μ j - matrixDetDef h f μ (j + 1) ≤ μ i := by
  by_cases h_step_hyp_59622 : sumDef_474 f h ≤ j
  · rw [combinatorics_graph_eq_zero_lem_254 h_step_hyp_59622, combinatorics_graph_eq_zero_lem_254 (show sumDef_474 f h ≤ j + 1 by omega), sub_zero]
    exact hμ i hi
  · push_neg at h_step_hyp_59622
    obtain ⟨k, hk, h1, h2⟩ := sum_exists_lem_156 h_step_hyp_59622
    rw [combinatorics_graph_eq_lem_2556 hk h1 h2]
    apply hanti i k _ hk
    by_contra hc
    have := mono_exists_lem_8 (f := f) (show k + 1 ≤ i + 1 by omega)
    omega

private theorem combinatorics_graph_le_lem_1538 (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : j < sumDef_474 f i) :
    μ i ≤ matrixDetDef h f μ j - matrixDetDef h f μ (j + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := sum_exists_lem_156 (lt_of_lt_of_le hj (mono_exists_lem_8 (f := f) hi.le))
  rw [combinatorics_graph_eq_lem_2556 hk h1 h2]
  apply hanti k i _ hi
  by_contra hc
  have := mono_exists_lem_8 (f := f) (show i ≤ k by omega)
  omega

theorem combinatorics_graph_le_lem_958 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i ≤ matrixDetDef h f μ j := by
  have mvpoly_poly_ideal_exists_lem_42 : ∀ d, combinatoricsGraphDef_84 h f μ i - ((sumDef_474 f (i + 1) + d : ℕ) : ℝ) * μ i ≤
      matrixDetDef h f μ (sumDef_474 f (i + 1) + d) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]; exact (combinatorics_graph_eq_lem_6058 hi (mono_exists_lem_8 (Nat.le_succ i)) le_rfl).ge
    | succ d ih =>
      have hs := combinatorics_graph_le_lem_2956 hμ hanti hi (show sumDef_474 f (i + 1) ≤ sumDef_474 f (i + 1) + d by omega)
      rw [← add_assoc]
      push_cast at ih hs ⊢
      linarith
  have h_step_hyp_8128 : ∀ d, d ≤ sumDef_474 f i → combinatoricsGraphDef_84 h f μ i - ((sumDef_474 f i - d : ℕ) : ℝ) * μ i ≤
      matrixDetDef h f μ (sumDef_474 f i - d) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]; exact (combinatorics_graph_eq_lem_6058 hi le_rfl (mono_exists_lem_8 (Nat.le_succ i))).ge
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := combinatorics_graph_le_lem_1538 hanti hi (show sumDef_474 f i - (d + 1) < sumDef_474 f i by omega)
      rw [show sumDef_474 f i - (d + 1) + 1 = sumDef_474 f i - d by omega] at hs
      rw [Nat.cast_sub (by omega : d ≤ sumDef_474 f i)] at ih'
      rw [Nat.cast_sub hd]
      push_cast at ih' ⊢
      linarith
  rcases le_total j (sumDef_474 f i) with hj | hj
  · have := h_step_hyp_8128 (sumDef_474 f i - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  · by_cases hj2 : j ≤ sumDef_474 f (i + 1)
    · exact (combinatorics_graph_eq_lem_6058 hi hj hj2).ge
    · have := mvpoly_poly_ideal_exists_lem_42 (j - sumDef_474 f (i + 1))
      rwa [show sumDef_474 f (i + 1) + (j - sumDef_474 f (i + 1)) = j by omega] at this

theorem combinatorics_graph_le_lem_1718 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : tangent_2 h f μ i j ≤ matrixDetDef h f μ j := by
  unfold tangent_2
  exact max_le (combinatorics_graph_le_lem_702 hμ j) (combinatorics_graph_le_lem_958 hμ hanti hi j)

theorem combinatorics_graph_le_lem_2144 (i j : ℕ) : 0 ≤ tangent_2 h f μ i j := by unfold tangent_2; exact le_max_left _ _

theorem combinatorics_graph_eq_lem_3206 (hμ : ∀ i < h, 0 ≤ μ i) {i j : ℕ} (hi : i < h) (hj : j < f i) :
    tangent_2 h f μ i j = combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i := by
  unfold tangent_2
  apply max_eq_right
  have h1 : (j : ℝ) ≤ sumDef_474 f (i + 1) := by exact_mod_cast (show j ≤ sumDef_474 f (i + 1) by rw [mono_eq_lem_30]; omega)
  have h2 := mul_le_mul_of_nonneg_right h1 (hμ i hi)
  have h3 := combinatorics_graph_le_lem_702 (f := f) hμ (sumDef_474 f (i + 1))
  unfold combinatoricsGraphDef_84
  linarith

theorem combinatorics_graph_le_lem_580 {i : ℕ} (h_step_hyp_31552 : 0 ≤ μ i) : Antitone (tangent_2 h f μ i) := by
  intro a b hab
  unfold tangent_2
  apply max_le_max le_rfl
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2 := mul_le_mul_of_nonneg_right h1 h_step_hyp_31552
  linarith

theorem combinatorics_graph_le_lem_926 {i : ℕ} (h_step_hyp_31552 : 0 ≤ μ i) (j : ℕ) :
    0 ≤ tangent_2 h f μ i j - tangent_2 h f μ i (j + 1) ∧
      tangent_2 h f μ i j - tangent_2 h f μ i (j + 1) ≤ μ i := by
  have e : tangent_2 h f μ i (j + 1) = max 0 ((combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold tangent_2; congr 1; push_cast; ring
  rw [e]
  unfold tangent_2
  exact ArtinDedekindLSeries.Local2.CoreArithmeticNs3870.artin_galois_exists_lem_226 h_step_hyp_31552

theorem combinatorics_graph_eq_zero_lem_628 {i : ℕ} (h_step_hyp_31552 : 0 ≤ μ i) (j : ℕ) :
    tangent_2 h f μ i j - tangent_2 h f μ i (j + 1) = μ i ∨ tangent_2 h f μ i (j + 1) = 0 := by
  have e : tangent_2 h f μ i (j + 1) = max 0 ((combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold tangent_2; congr 1; push_cast; ring
  rw [e]
  unfold tangent_2
  exact ArtinDedekindLSeries.Local2.CoreArithmeticNs3870.abs_eq_zero_lem_28 h_step_hyp_31552

theorem sum_mem_lem_832 (hμ : ∀ i < h, 0 ≤ μ i) {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.range (f i), tangent_2 h f μ i j =
      (f i : ℝ) * combinatoricsGraphDef_84 h f μ i - μ i * ((f i).choose 2 : ℝ) := by
  have e : ∀ j ∈ Finset.range (f i), tangent_2 h f μ i j = combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i :=
    fun j hj => combinatorics_graph_eq_lem_3206 hμ hi (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl e,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    ArtinDedekindLSeries.Local2.CoreArithmeticNs3870.abs_sum_le_lem_198]
  ring

theorem sum_mem_lem_76 {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.Ico (sumDef_474 f i) (sumDef_474 f (i + 1)), matrixDetDef h f μ j =
      (f i : ℝ) * matrixDetDef h f μ (sumDef_474 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ) := by
  have hc := mono_eq_lem_30 (f := f) i
  rw [Finset.sum_Ico_eq_sum_range, show sumDef_474 f (i + 1) - sumDef_474 f i = f i by omega]
  have e : ∀ k ∈ Finset.range (f i), matrixDetDef h f μ (sumDef_474 f i + k) =
      matrixDetDef h f μ (sumDef_474 f (i + 1)) + ((f i : ℝ) * μ i - (k : ℝ) * μ i) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [combinatorics_graph_eq_lem_6058 (j := sumDef_474 f i + k) hi (by omega) (by omega)]
    unfold combinatoricsGraphDef_84
    rw [hc]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, ArtinDedekindLSeries.Local2.CoreArithmeticNs3870.abs_sum_le_lem_198,
    Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

theorem combinatorics_graph_eq_lem_40 :
    ∑ j ∈ Finset.range (sumDef_474 f h), matrixDetDef h f μ j =
      ∑ i ∈ Finset.range h,
        ((f i : ℝ) * matrixDetDef h f μ (sumDef_474 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
  have key : ∀ n ≤ h, ∑ j ∈ Finset.range (sumDef_474 f n), matrixDetDef h f μ j =
      ∑ i ∈ Finset.range n,
        ((f i : ℝ) * matrixDetDef h f μ (sumDef_474 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
    intro n; induction n with
    | zero => intro _; simp [sumDef_474]
    | succ n ih =>
      intro hn
      rw [← Finset.sum_range_add_sum_Ico _ (mono_exists_lem_8 (f := f) (Nat.le_succ n)), ih (by omega),
        sum_mem_lem_76 (i := n) (by omega), Finset.sum_range_succ]
  exact key h le_rfl

theorem sum_mem_lem_1810 (hμ : ∀ i < h, 0 ≤ μ i) :
    ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range (f i), tangent_2 h f μ i j -
        ∑ j ∈ Finset.range (sumDef_474 f h), matrixDetDef h f μ j =
      ∑ i ∈ Finset.range h, (f i : ℝ) * μ i * (sumDef_474 f i : ℝ) := by
  rw [combinatorics_graph_eq_lem_40, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_mem_lem_832 hμ (Finset.mem_range.1 hi)]
  unfold combinatoricsGraphDef_84
  rw [mono_eq_lem_30, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

open scoped Classical in
def drop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if Int.fract (combinatoricsGraphDef_84 h f μ i / μ i) * μ i < t then Int.fract (combinatoricsGraphDef_84 h f μ i / μ i) * μ i else 0

def IsCombinatoricsGraphLePred6 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i j : ℕ) : ℝ :=
  max 0 (combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i - drop h f μ t i)

private theorem convex_measure_le_lem_2598 {t : ℝ} {i : ℕ} (h_step_hyp_31552 : 0 ≤ μ i) : 0 ≤ drop h f μ t i := by
  unfold drop
  split_ifs
  · exact mul_nonneg (Int.fract_nonneg _) h_step_hyp_31552
  · exact le_rfl

private theorem combinatorics_graph_le_lem_2766 {t : ℝ} (ht : 0 < t) (i : ℕ) : drop h f μ t i < t := by
  unfold drop
  split_ifs with hc
  · exact hc
  · exact ht

theorem combinatorics_graph_le_lem_2988 {t : ℝ} {i : ℕ} (h_step_hyp_31552 : 0 ≤ μ i) (j : ℕ) :
    IsCombinatoricsGraphLePred6 h f μ t i j ≤ tangent_2 h f μ i j := by
  unfold IsCombinatoricsGraphLePred6 tangent_2
  have := convex_measure_le_lem_2598 (h := h) (f := f) (t := t) h_step_hyp_31552
  exact max_le_max le_rfl (by linarith)

theorem combinatorics_graph_lt_lem_810 {t : ℝ} (ht : 0 < t) {i : ℕ} (h_step_hyp_31552 : 0 ≤ μ i) (j : ℕ) :
    tangent_2 h f μ i j - t < IsCombinatoricsGraphLePred6 h f μ t i j := by
  unfold IsCombinatoricsGraphLePred6 tangent_2
  have hd := combinatorics_graph_le_lem_2766 (h := h) (f := f) (μ := μ) ht i
  rcases le_total 0 (combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i) with hx | hx
  · rw [max_eq_right hx]
    have := le_max_right 0 (combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith
  · rw [max_eq_left hx]
    have := le_max_left 0 (combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith

theorem combinatorics_graph_eq_zero_lem_314 (hμ : ∀ i < h, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < h)
    (htμ : t ≤ μ i) (j : ℕ) :
    IsCombinatoricsGraphLePred6 h f μ t i j - IsCombinatoricsGraphLePred6 h f μ t i (j + 1) = 0 ∨
      (t ≤ IsCombinatoricsGraphLePred6 h f μ t i j - IsCombinatoricsGraphLePred6 h f μ t i (j + 1) ∧
        IsCombinatoricsGraphLePred6 h f μ t i j - IsCombinatoricsGraphLePred6 h f μ t i (j + 1) ≤ μ i) := by
  have val_fld_1682 : IsCombinatoricsGraphLePred6 h f μ t i (j + 1) =
      max 0 (combinatoricsGraphDef_84 h f μ i - (j : ℝ) * μ i - drop h f μ t i - μ i) := by
    unfold IsCombinatoricsGraphLePred6; congr 1; push_cast; ring
  rw [val_fld_1682]
  exact ArtinDedekindLSeries.Local2.CoreArithmeticNs3870.core_arithmetic_eq_zero_lem_416 ht htμ j _ rfl

theorem sum_le_lem_1224 {t : ℝ} (ht : 0 < t) {i : ℕ} (h_step_hyp_31552 : 0 ≤ μ i) :
    ∑ j ∈ Finset.range (f i), tangent_2 h f μ i j - (f i : ℝ) * t ≤
      ∑ j ∈ Finset.range (f i), IsCombinatoricsGraphLePred6 h f μ t i j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f i)) =>
    (combinatorics_graph_lt_lem_810 (h := h) (f := f) (μ := μ) ht h_step_hyp_31552 j).le
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

end ArtinDedekindLSeries.Local2.CoreArithmeticNs132

