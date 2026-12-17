module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Proofs.Finset.FinsetSumEq21

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.aux_sym_239

def aux_sym_7782 (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, f k

def aux_decl_341 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, μ i * ((aux_sym_7782 f (i + 1) - max j (aux_sym_7782 f i) : ℕ) : ℝ)

def aux_sym_977 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  aux_decl_341 h f μ (aux_sym_7782 f (i + 1)) + (aux_sym_7782 f (i + 1) : ℝ) * μ i

def aux_decl_207 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (aux_sym_977 h f μ i - (j : ℝ) * μ i)

variable {h : ℕ} {f : ℕ → ℕ} {μ : ℕ → ℝ}

theorem aux_eq_lem_4242 (i : ℕ) : aux_sym_7782 f (i + 1) = aux_sym_7782 f i + f i := Finset.sum_range_succ _ _

theorem aux_mono_lem_79 : Monotone (aux_sym_7782 f) :=
  monotone_nat_of_le_succ fun n => by rw [aux_eq_lem_4242]; omega

theorem aux_lem_14807 {n k : ℕ} (hk : k < aux_sym_7782 f n) : ∃ i < n, aux_sym_7782 f i ≤ k ∧ k < aux_sym_7782 f (i + 1) := by
  induction n with
  | zero => simp [aux_sym_7782] at hk
  | succ n ih =>
    by_cases hk' : k < aux_sym_7782 f n
    · obtain ⟨i, hi, h1, h2⟩ := ih hk'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hk⟩

private theorem aux_le_lem_10022 (a b j : ℕ) :
    b - max j a = b - max (j + 1) a + (if a ≤ j ∧ j < b then 1 else 0) := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private theorem finset_sum_le_lem_9 (j : ℕ) :
    aux_decl_341 h f μ j - aux_decl_341 h f μ (j + 1) =
      ∑ k ∈ Finset.range h, μ k * (if aux_sym_7782 f k ≤ j ∧ j < aux_sym_7782 f (k + 1) then 1 else 0) := by
  unfold aux_decl_341
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_le_lem_10022 (aux_sym_7782 f k) (aux_sym_7782 f (k + 1)) j]
  push_cast; ring

theorem aux_eq_lem_7010 {i j : ℕ} (hi : i < h) (hj : aux_sym_7782 f i ≤ j) (hj' : j < aux_sym_7782 f (i + 1)) :
    aux_decl_341 h f μ j - aux_decl_341 h f μ (j + 1) = μ i := by
  rw [finset_sum_le_lem_9, Finset.sum_eq_single i]
  · rw [if_pos ⟨hj, hj'⟩, mul_one]
  · intro k _ hki
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have := aux_mono_lem_79 (f := f) (show k + 1 ≤ i by omega); omega
    · have := aux_mono_lem_79 (f := f) (show i + 1 ≤ k by omega); omega
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem aux_eq_zero_lem_866 {j : ℕ} (hj : aux_sym_7782 f h ≤ j) : aux_decl_341 h f μ j = 0 := by
  unfold aux_decl_341
  refine Finset.sum_eq_zero fun i hi => ?_
  have := aux_mono_lem_79 (f := f) (show i + 1 ≤ h from Finset.mem_range.1 hi)
  rw [Nat.sub_eq_zero_of_le (le_trans (le_trans this hj) (le_max_left _ _)), Nat.cast_zero, mul_zero]

theorem aux_sym_10503 : aux_decl_341 h f μ 0 = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := by
  unfold aux_decl_341
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (Nat.zero_le _), aux_eq_lem_4242, Nat.add_sub_cancel_left]
  ring

theorem aux_le_lem_2416 (hμ : ∀ i < h, 0 ≤ μ i) (j : ℕ) : 0 ≤ aux_decl_341 h f μ j := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)

theorem aux_lem_22539 (hμ : ∀ i < h, 0 ≤ μ i) : Antitone (aux_decl_341 h f μ) := by
  intro a b hab
  unfold aux_decl_341
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i (Finset.mem_range.1 hi))
  exact_mod_cast Nat.sub_le_sub_left (max_le_max hab le_rfl) _

theorem aux_le_lem_5195 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {j k : ℕ} (hjk : j ≤ k) :
    aux_decl_341 h f μ k - aux_decl_341 h f μ (k + 1) ≤ aux_decl_341 h f μ j - aux_decl_341 h f μ (j + 1) := by
  by_cases hk : aux_sym_7782 f h ≤ k
  · rw [aux_eq_zero_lem_866 hk, aux_eq_zero_lem_866 (show aux_sym_7782 f h ≤ k + 1 by omega), sub_zero]
    exact sub_nonneg.2 (aux_lem_22539 hμ (Nat.le_succ j))
  · push_neg at hk
    obtain ⟨b, hb, hb1, hb2⟩ := aux_lem_14807 hk
    obtain ⟨a, ha, aux_sym_4153, aux_sym_2090⟩ := aux_lem_14807 (lt_of_le_of_lt hjk hk)
    rw [aux_eq_lem_7010 hb hb1 hb2, aux_eq_lem_7010 ha aux_sym_4153 aux_sym_2090]
    apply hanti a b _ hb
    by_contra hc
    have := aux_mono_lem_79 (f := f) (show b + 1 ≤ a by omega)
    omega

theorem aux_le_lem_4561 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i) (j : ℕ) :
    aux_decl_341 h f μ j ≤ (aux_sym_7782 f h : ℝ) * μ 0 := by
  calc aux_decl_341 h f μ j ≤ aux_decl_341 h f μ 0 := aux_lem_22539 hμ (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := aux_sym_10503
    _ ≤ ∑ i ∈ Finset.range h, (f i : ℝ) * μ 0 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hanti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (aux_sym_7782 f h : ℝ) * μ 0 := by unfold aux_sym_7782; rw [Nat.cast_sum, Finset.sum_mul]

theorem aux_eq_lem_15799 {i j : ℕ} (hi : i < h) (hj : aux_sym_7782 f i ≤ j) (hj' : j ≤ aux_sym_7782 f (i + 1)) :
    aux_decl_341 h f μ j = aux_sym_977 h f μ i - (j : ℝ) * μ i := by
  have key : ∀ d j, j + d = aux_sym_7782 f (i + 1) → aux_sym_7782 f i ≤ j →
      aux_decl_341 h f μ j = aux_decl_341 h f μ (aux_sym_7782 f (i + 1)) + (d : ℝ) * μ i := by
    intro d; induction d with
    | zero => intro j hj _; rw [← hj]; simp
    | succ d ih =>
      intro j hj hj0
      have hs := aux_eq_lem_7010 (μ := μ) hi hj0 (show j < aux_sym_7782 f (i + 1) by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 : aux_decl_341 h f μ j = aux_decl_341 h f μ (j + 1) + μ i := by linarith
      rw [h2, h1]
      push_cast
      ring
  rw [key (aux_sym_7782 f (i + 1) - j) j (by omega) hj]
  unfold aux_sym_977; rw [Nat.cast_sub hj']; ring

private theorem aux_le_lem_10030 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : aux_sym_7782 f (i + 1) ≤ j) :
    aux_decl_341 h f μ j - aux_decl_341 h f μ (j + 1) ≤ μ i := by
  by_cases h_step_52762 : aux_sym_7782 f h ≤ j
  · rw [aux_eq_zero_lem_866 h_step_52762, aux_eq_zero_lem_866 (show aux_sym_7782 f h ≤ j + 1 by omega), sub_zero]
    exact hμ i hi
  · push_neg at h_step_52762
    obtain ⟨k, hk, h1, h2⟩ := aux_lem_14807 h_step_52762
    rw [aux_eq_lem_7010 hk h1 h2]
    apply hanti i k _ hk
    by_contra hc
    have := aux_mono_lem_79 (f := f) (show k + 1 ≤ i + 1 by omega)
    omega

private theorem aux_le_lem_5269 (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : j < aux_sym_7782 f i) :
    μ i ≤ aux_decl_341 h f μ j - aux_decl_341 h f μ (j + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := aux_lem_14807 (lt_of_lt_of_le hj (aux_mono_lem_79 (f := f) hi.le))
  rw [aux_eq_lem_7010 hk h1 h2]
  apply hanti k i _ hi
  by_contra hc
  have := aux_mono_lem_79 (f := f) (show i ≤ k by omega)
  omega

theorem aux_le_lem_3358 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : aux_sym_977 h f μ i - (j : ℝ) * μ i ≤ aux_decl_341 h f μ j := by
  have aux_sym_10764 : ∀ d, aux_sym_977 h f μ i - ((aux_sym_7782 f (i + 1) + d : ℕ) : ℝ) * μ i ≤
      aux_decl_341 h f μ (aux_sym_7782 f (i + 1) + d) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]; exact (aux_eq_lem_15799 hi (aux_mono_lem_79 (Nat.le_succ i)) le_rfl).ge
    | succ d ih =>
      have hs := aux_le_lem_10030 hμ hanti hi (show aux_sym_7782 f (i + 1) ≤ aux_sym_7782 f (i + 1) + d by omega)
      rw [← add_assoc]
      push_cast at ih hs ⊢
      linarith
  have h_step_7145 : ∀ d, d ≤ aux_sym_7782 f i → aux_sym_977 h f μ i - ((aux_sym_7782 f i - d : ℕ) : ℝ) * μ i ≤
      aux_decl_341 h f μ (aux_sym_7782 f i - d) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]; exact (aux_eq_lem_15799 hi le_rfl (aux_mono_lem_79 (Nat.le_succ i))).ge
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := aux_le_lem_5269 hanti hi (show aux_sym_7782 f i - (d + 1) < aux_sym_7782 f i by omega)
      rw [show aux_sym_7782 f i - (d + 1) + 1 = aux_sym_7782 f i - d by omega] at hs
      rw [Nat.cast_sub (by omega : d ≤ aux_sym_7782 f i)] at ih'
      rw [Nat.cast_sub hd]
      push_cast at ih' ⊢
      linarith
  rcases le_total j (aux_sym_7782 f i) with hj | hj
  · have := h_step_7145 (aux_sym_7782 f i - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  · by_cases hj2 : j ≤ aux_sym_7782 f (i + 1)
    · exact (aux_eq_lem_15799 hi hj hj2).ge
    · have := aux_sym_10764 (j - aux_sym_7782 f (i + 1))
      rwa [show aux_sym_7782 f (i + 1) + (j - aux_sym_7782 f (i + 1)) = j by omega] at this

theorem aux_le_lem_5737 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : aux_decl_207 h f μ i j ≤ aux_decl_341 h f μ j := by
  unfold aux_decl_207
  exact max_le (aux_le_lem_2416 hμ j) (aux_le_lem_3358 hμ hanti hi j)

theorem aux_le_lem_7322 (i j : ℕ) : 0 ≤ aux_decl_207 h f μ i j := by unfold aux_decl_207; exact le_max_left _ _

theorem aux_eq_lem_8706 (hμ : ∀ i < h, 0 ≤ μ i) {i j : ℕ} (hi : i < h) (hj : j < f i) :
    aux_decl_207 h f μ i j = aux_sym_977 h f μ i - (j : ℝ) * μ i := by
  unfold aux_decl_207
  apply max_eq_right
  have h1 : (j : ℝ) ≤ aux_sym_7782 f (i + 1) := by exact_mod_cast (show j ≤ aux_sym_7782 f (i + 1) by rw [aux_eq_lem_4242]; omega)
  have h2 := mul_le_mul_of_nonneg_right h1 (hμ i hi)
  have h3 := aux_le_lem_2416 (f := f) hμ (aux_sym_7782 f (i + 1))
  unfold aux_sym_977
  linarith

theorem aux_lem_6426 {i : ℕ} (h_step_27829 : 0 ≤ μ i) : Antitone (aux_decl_207 h f μ i) := by
  intro a b hab
  unfold aux_decl_207
  apply max_le_max le_rfl
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2 := mul_le_mul_of_nonneg_right h1 h_step_27829
  linarith

theorem aux_le_lem_3225 {i : ℕ} (h_step_27829 : 0 ≤ μ i) (j : ℕ) :
    0 ≤ aux_decl_207 h f μ i j - aux_decl_207 h f μ i (j + 1) ∧
      aux_decl_207 h f μ i j - aux_decl_207 h f μ i (j + 1) ≤ μ i := by
  have e : aux_decl_207 h f μ i (j + 1) = max 0 ((aux_sym_977 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold aux_decl_207; congr 1; push_cast; ring
  rw [e]
  unfold aux_decl_207
  exact aux_sym_10207.aux_sym_141.FinsetSumNs15.aux_lem_7664 h_step_27829

theorem aux_eq_zero_lem_2152 {i : ℕ} (h_step_27829 : 0 ≤ μ i) (j : ℕ) :
    aux_decl_207 h f μ i j - aux_decl_207 h f μ i (j + 1) = μ i ∨ aux_decl_207 h f μ i (j + 1) = 0 := by
  have e : aux_decl_207 h f μ i (j + 1) = max 0 ((aux_sym_977 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold aux_decl_207; congr 1; push_cast; ring
  rw [e]
  unfold aux_decl_207
  exact aux_sym_10207.aux_sym_141.FinsetSumNs15.aux_eq_zero_lem_264 h_step_27829

theorem finset_sum_mem_lem_32 (hμ : ∀ i < h, 0 ≤ μ i) {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.range (f i), aux_decl_207 h f μ i j =
      (f i : ℝ) * aux_sym_977 h f μ i - μ i * ((f i).choose 2 : ℝ) := by
  have e : ∀ j ∈ Finset.range (f i), aux_decl_207 h f μ i j = aux_sym_977 h f μ i - (j : ℝ) * μ i :=
    fun j hj => aux_eq_lem_8706 hμ hi (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl e,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    aux_sym_10207.aux_sym_141.FinsetSumNs15.finset_sum_eq_lem_132]
  ring

theorem finset_sum_mem_lem_5 {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.Ico (aux_sym_7782 f i) (aux_sym_7782 f (i + 1)), aux_decl_341 h f μ j =
      (f i : ℝ) * aux_decl_341 h f μ (aux_sym_7782 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ) := by
  have hc := aux_eq_lem_4242 (f := f) i
  rw [Finset.sum_Ico_eq_sum_range, show aux_sym_7782 f (i + 1) - aux_sym_7782 f i = f i by omega]
  have e : ∀ k ∈ Finset.range (f i), aux_decl_341 h f μ (aux_sym_7782 f i + k) =
      aux_decl_341 h f μ (aux_sym_7782 f (i + 1)) + ((f i : ℝ) * μ i - (k : ℝ) * μ i) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [aux_eq_lem_15799 (j := aux_sym_7782 f i + k) hi (by omega) (by omega)]
    unfold aux_sym_977
    rw [hc]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, aux_sym_10207.aux_sym_141.FinsetSumNs15.finset_sum_eq_lem_132,
    Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

theorem aux_lem_447 :
    ∑ j ∈ Finset.range (aux_sym_7782 f h), aux_decl_341 h f μ j =
      ∑ i ∈ Finset.range h,
        ((f i : ℝ) * aux_decl_341 h f μ (aux_sym_7782 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
  have key : ∀ n ≤ h, ∑ j ∈ Finset.range (aux_sym_7782 f n), aux_decl_341 h f μ j =
      ∑ i ∈ Finset.range n,
        ((f i : ℝ) * aux_decl_341 h f μ (aux_sym_7782 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
    intro n; induction n with
    | zero => intro _; simp [aux_sym_7782]
    | succ n ih =>
      intro hn
      rw [← Finset.sum_range_add_sum_Ico _ (aux_mono_lem_79 (f := f) (Nat.le_succ n)), ih (by omega),
        finset_sum_mem_lem_5 (i := n) (by omega), Finset.sum_range_succ]
  exact key h le_rfl

theorem finset_sum_mem_lem_82 (hμ : ∀ i < h, 0 ≤ μ i) :
    ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range (f i), aux_decl_207 h f μ i j -
        ∑ j ∈ Finset.range (aux_sym_7782 f h), aux_decl_341 h f μ j =
      ∑ i ∈ Finset.range h, (f i : ℝ) * μ i * (aux_sym_7782 f i : ℝ) := by
  rw [aux_lem_447, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [finset_sum_mem_lem_32 hμ (Finset.mem_range.1 hi)]
  unfold aux_sym_977
  rw [aux_eq_lem_4242, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

open scoped Classical in
def drop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if Int.fract (aux_sym_977 h f μ i / μ i) * μ i < t then Int.fract (aux_sym_977 h f μ i / μ i) * μ i else 0

def auxDef_1280 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i j : ℕ) : ℝ :=
  max 0 (aux_sym_977 h f μ i - (j : ℝ) * μ i - drop h f μ t i)

private theorem aux_le_lem_6484 {t : ℝ} {i : ℕ} (h_step_27829 : 0 ≤ μ i) : 0 ≤ drop h f μ t i := by
  unfold drop
  split_ifs
  · exact mul_nonneg (Int.fract_nonneg _) h_step_27829
  · exact le_rfl

private theorem aux_lt_lem_1187 {t : ℝ} (ht : 0 < t) (i : ℕ) : drop h f μ t i < t := by
  unfold drop
  split_ifs with hc
  · exact hc
  · exact ht

theorem aux_le_lem_10108 {t : ℝ} {i : ℕ} (h_step_27829 : 0 ≤ μ i) (j : ℕ) :
    auxDef_1280 h f μ t i j ≤ aux_decl_207 h f μ i j := by
  unfold auxDef_1280 aux_decl_207
  have := aux_le_lem_6484 (h := h) (f := f) (t := t) h_step_27829
  exact max_le_max le_rfl (by linarith)

theorem aux_lt_lem_1324 {t : ℝ} (ht : 0 < t) {i : ℕ} (h_step_27829 : 0 ≤ μ i) (j : ℕ) :
    aux_decl_207 h f μ i j - t < auxDef_1280 h f μ t i j := by
  unfold auxDef_1280 aux_decl_207
  have hd := aux_lt_lem_1187 (h := h) (f := f) (μ := μ) ht i
  rcases le_total 0 (aux_sym_977 h f μ i - (j : ℝ) * μ i) with hx | hx
  · rw [max_eq_right hx]
    have := le_max_right 0 (aux_sym_977 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith
  · rw [max_eq_left hx]
    have := le_max_left 0 (aux_sym_977 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith

theorem aux_sym_5660 (hμ : ∀ i < h, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < h)
    (htμ : t ≤ μ i) (j : ℕ) :
    auxDef_1280 h f μ t i j - auxDef_1280 h f μ t i (j + 1) = 0 ∨
      (t ≤ auxDef_1280 h f μ t i j - auxDef_1280 h f μ t i (j + 1) ∧
        auxDef_1280 h f μ t i j - auxDef_1280 h f μ t i (j + 1) ≤ μ i) := by
  have aux_sym_2961 : auxDef_1280 h f μ t i (j + 1) =
      max 0 (aux_sym_977 h f μ i - (j : ℝ) * μ i - drop h f μ t i - μ i) := by
    unfold auxDef_1280; congr 1; push_cast; ring
  rw [aux_sym_2961]
  exact aux_sym_10207.aux_sym_141.FinsetSumNs15.aux_eq_zero_lem_831 ht htμ j _ rfl

theorem finset_sum_le_lem_109 {t : ℝ} (ht : 0 < t) {i : ℕ} (h_step_27829 : 0 ≤ μ i) :
    ∑ j ∈ Finset.range (f i), aux_decl_207 h f μ i j - (f i : ℝ) * t ≤
      ∑ j ∈ Finset.range (f i), auxDef_1280 h f μ t i j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f i)) =>
    (aux_lt_lem_1324 (h := h) (f := f) (μ := μ) ht h_step_27829 j).le
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

end aux_sym_10207.aux_sym_141.aux_sym_239

