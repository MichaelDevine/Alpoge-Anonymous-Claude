module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154

namespace CombinatoricsGraphNs94

theorem card_abs_le_lem_60 (P : ℕ → Prop) [DecidablePred P] (η : ℝ) (l₀ M : ℕ)
    (hP : ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η →
      ¬ (P m ∧ P (m + s) ∧ P (m + t)))
    {a L : ℕ} (ha : M ≤ a) (hPa : P a) (hL : (L : ℝ) ≤ (a : ℝ) ^ η) :
    {m ∈ Finset.Icc a (a + L) | P m}.card ≤ 2 * (l₀ + 1) := by
  classical
  set W := {m ∈ Finset.Icc a (a + L) | P m} with h_eq_hyp_5796
  by_cases h_norm_le_hyp_172 : ∃ b, b ∈ W ∧ a + l₀ < b
  · obtain ⟨h_step_hyp_63144, hb⟩ := Nat.find_spec h_norm_le_hyp_172
    set b := Nat.find h_norm_le_hyp_172
    have h_eq_hyp_5670 := Finset.mem_Icc.1 (Finset.mem_filter.1 h_step_hyp_63144).1
    have hsub : W ⊆ Finset.Icc a (a + l₀) ∪ Finset.Icc b (b + l₀) := by
      intro m hm
      have hm' := Finset.mem_filter.1 hm
      have h_ne_zero_hyp_884 := Finset.mem_Icc.1 hm'.1
      simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h1 : m ≤ a + l₀
      · exact Or.inl ⟨h_ne_zero_hyp_884.1, h1⟩
      · right
        have artin_galois_exists_lem_376 : b ≤ m := Nat.find_min' h_norm_le_hyp_172 ⟨hm, by omega⟩
        refine ⟨artin_galois_exists_lem_376, ?_⟩
        by_contra h2
        apply hP a (b - a) (m - a) ha (by omega) (by omega)
        · calc ((m - a : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : m - a ≤ L)
            _ ≤ _ := hL
        · refine ⟨hPa, ?_, ?_⟩
          · rw [show a + (b - a) = b by omega]; exact (Finset.mem_filter.1 h_step_hyp_63144).2
          · rw [show a + (m - a) = m by omega]; exact hm'.2
    calc W.card ≤ (Finset.Icc a (a + l₀) ∪ Finset.Icc b (b + l₀)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc a (a + l₀)).card + (Finset.Icc b (b + l₀)).card := Finset.card_union_le _ _
      _ = 2 * (l₀ + 1) := by simp only [Nat.card_Icc]; omega
  · simp only [not_exists, not_and, not_lt] at h_norm_le_hyp_172
    calc W.card ≤ (Finset.Icc a (a + l₀)).card := by
          apply Finset.card_le_card
          intro m hm
          have := Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1
          exact Finset.mem_Icc.2 ⟨this.1, h_norm_le_hyp_172 m hm⟩
      _ ≤ 2 * (l₀ + 1) := by simp only [Nat.card_Icc]; omega

theorem card_abs_le_lem_40 (P : ℕ → Prop) [DecidablePred P] (η : ℝ) (l₀ M : ℕ) (hη : 0 < η)
    (hP : ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η →
      ¬ (P m ∧ P (m + s) ∧ P (m + t)))
    {lo L X : ℕ} (hM : M ≤ lo) (hL : (L : ℝ) ≤ (lo : ℝ) ^ η) :
    ∀ n lo' : ℕ, lo ≤ lo' → X + 1 ≤ lo' + n * (L + 1) →
      {m ∈ Finset.Icc lo' X | P m}.card ≤ 2 * (l₀ + 1) * n := by
  intro n
  induction n with
  | zero =>
    intro lo' _ hX
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  | succ n ih =>
    intro lo' hlo hX
    set T := {m ∈ Finset.Icc lo' X | P m} with h_step_hyp_60652
    rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT]; simp
    set a := T.min' hT
    have h_step_hyp_25766 : a ∈ T := T.min'_mem hT
    have haI := Finset.mem_Icc.1 (Finset.mem_filter.1 h_step_hyp_25766).1
    have h_le_hyp_5712 : (L : ℝ) ≤ (a : ℝ) ^ η :=
      hL.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : lo ≤ a)) hη.le)
    have hsub : T ⊆ {m ∈ Finset.Icc a (a + L) | P m} ∪ {m ∈ Finset.Icc (a + L + 1) X | P m} := by
      intro m hm
      have ham : a ≤ m := T.min'_le m hm
      have hm' := Finset.mem_filter.1 hm
      have h_ne_zero_hyp_884 := Finset.mem_Icc.1 hm'.1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      by_cases h : m ≤ a + L
      · exact Or.inl ⟨⟨ham, h⟩, hm'.2⟩
      · exact Or.inr ⟨⟨by omega, h_ne_zero_hyp_884.2⟩, hm'.2⟩
    have h1 := card_abs_le_lem_60 P η l₀ M hP (a := a) (L := L) (by omega) (Finset.mem_filter.1 h_step_hyp_25766).2 h_le_hyp_5712
    have h2 := ih (a + L + 1) (by omega) (by rw [Nat.succ_mul] at hX; omega)
    calc T.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 * (l₀ + 1) + 2 * (l₀ + 1) * n := Nat.add_le_add h1 h2
      _ = 2 * (l₀ + 1) * (n + 1) := by ring

theorem combinatorics_graph_le_lem_2838 {η : ℝ} (hη : 0 < η) (h_step_hyp_33804 : η ≤ 1 / 2) {X : ℕ} (hX : 2 ≤ X) :
    (X : ℝ) ^ η ≤ 2 * ((X / 2 : ℕ) : ℝ) ^ η := by
  have h4 : (X : ℝ) ≤ 4 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ 4 * (X / 2))
  have h_eq_hyp_1048 : (4 : ℝ) ^ η ≤ 2 := by
    calc (4 : ℝ) ^ η ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h_step_hyp_33804
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  calc (X : ℝ) ^ η ≤ (4 * ((X / 2 : ℕ) : ℝ)) ^ η :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h4 hη.le
    _ = (4 : ℝ) ^ η * ((X / 2 : ℕ) : ℝ) ^ η := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 2 * ((X / 2 : ℕ) : ℝ) ^ η := by
        gcongr

theorem combinatorics_graph_le_lem_1390 {η : ℝ} (h_step_hyp_33804 : η ≤ 1 / 2) (X : ℕ) :
    ((X / 2 : ℕ) : ℝ) ^ (1 - η) ≤ 3 / 4 * (X : ℝ) ^ (1 - η) := by
  have hY : ((X / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * X := by
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := 2)
    push_cast at this
    linarith
  have h_le_hyp_1738 : (1 / 2 : ℝ) ^ (1 - η) ≤ 3 / 4 := by
    calc (1 / 2 : ℝ) ^ (1 - η) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = √(1 / 2) := (Real.sqrt_eq_rpow _).symm
      _ ≤ 3 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc ((X / 2 : ℕ) : ℝ) ^ (1 - η) ≤ ((1 / 2 : ℝ) * X) ^ (1 - η) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hY (by linarith)
    _ = (1 / 2 : ℝ) ^ (1 - η) * (X : ℝ) ^ (1 - η) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 3 / 4 * (X : ℝ) ^ (1 - η) := by gcongr

theorem card_abs_le_lem_124 (P : ℕ → Prop) [DecidablePred P] (η : ℝ) (l₀ M : ℕ) (hη : 0 < η)
    (h_step_hyp_33804 : η ≤ 1 / 2)
    (hP : ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η →
      ¬ (P m ∧ P (m + s) ∧ P (m + t)))
    {X : ℕ} (hX : 2 * M + 2 ≤ X) :
    ({m ∈ Finset.Icc (X / 2 + 1) X | P m}.card : ℝ) ≤ 5 * (2 * (l₀ + 1) : ℕ) * (X : ℝ) ^ (1 - η) := by
  set Y := X / 2 with h_step_hyp_54166
  set L := ⌊(Y : ℝ) ^ η⌋₊ with h_log_abs_hyp_20
  set K := 2 * (l₀ + 1) with h_step_hyp_26958
  have h_norm_lt_hyp_42 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hL : (L : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) ^ η :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : Y ≤ Y + 1)) hη.le)
  set n := (X + 1) / (L + 1) + 1 with h_step_hyp_60768
  have hcover : X + 1 ≤ (Y + 1) + n * (L + 1) := by
    have h1 := Nat.div_add_mod (X + 1) (L + 1)
    have h2 := Nat.mod_lt (X + 1) (by omega : 0 < L + 1)
    have h3 : n * (L + 1) = (L + 1) * ((X + 1) / (L + 1)) + (L + 1) := by rw [h_step_hyp_60768]; ring
    omega
  have hcard := card_abs_le_lem_40 P η l₀ M hη hP (lo := Y + 1) (L := L) (X := X) (by omega) hL n
    (Y + 1) le_rfl hcover
  have h_step_hyp_25244 : ((Y : ℝ) ^ η) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have h_le_hyp_1738 := combinatorics_graph_le_lem_2838 hη h_step_hyp_33804 (X := X) (by omega)
  have mvpoly_poly_tot_deg_le_lem_206 : (X : ℝ) ^ (1 - η) * (X : ℝ) ^ η = X := by
    rw [← Real.rpow_add h_norm_lt_hyp_42]; simp
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
  have hq : (((X + 1) / (L + 1) : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (1 - η) := by
    have h_lt_hyp_998 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc (((X + 1) / (L + 1) : ℕ) : ℝ) ≤ ((X + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ 4 * (X : ℝ) ^ (1 - η) := by
        push_cast
        rw [div_le_iff₀ h_lt_hyp_998]
        have hX1 : ((X : ℝ) + 1) ≤ 2 * X := by
          have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
          linarith
        have hpos : 0 ≤ (X : ℝ) ^ (1 - η) := by positivity
        nlinarith
  calc ({m ∈ Finset.Icc (Y + 1) X | P m}.card : ℝ) ≤ ((K * n : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (K : ℝ) * (((X + 1) / (L + 1) : ℕ) : ℝ) + K := by rw [h_step_hyp_60768]; push_cast; ring
    _ ≤ (K : ℝ) * (4 * (X : ℝ) ^ (1 - η)) + K * (X : ℝ) ^ (1 - η) := by
        have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        gcongr
        nlinarith
    _ = 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by ring

end CombinatoricsGraphNs94

open CombinatoricsGraphNs94 in
theorem combinatorics_graph_eq_lem_4730 : CombinatoricsGraphNs94 := by
  intro P η l₀ M hη h_step_hyp_33804 hP
  classical
  set K := 2 * (l₀ + 1) with h_step_hyp_26958
  set X₀ := 2 * M + 2 with h_step_hyp_60256
  refine ⟨20 * (K : ℝ) + 2 * X₀, fun X => ?_⟩
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    have hC : (0 : ℝ) ≤ 20 * (K : ℝ) + 2 * X₀ := by positivity
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · have h0 : (1 - η) ≠ 0 := by linarith
      simp [Real.zero_rpow h0]
    have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
      Real.one_le_rpow (by exact_mod_cast hpos) (by linarith)
    by_cases hX : X < X₀
    · have h1 : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ X := by
        have : {m ∈ Finset.Icc 1 X | P m}.card ≤ X :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have h2 : (X : ℝ) ≤ X₀ := by exact_mod_cast hX.le
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h_step_hyp_61424 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      nlinarith
    · replace hX := not_lt.1 hX
      have hY : X / 2 < X := Nat.div_lt_self hpos (by norm_num)
      have hsplit : {m ∈ Finset.Icc 1 X | P m} ⊆
          {m ∈ Finset.Icc 1 (X / 2) | P m} ∪ {m ∈ Finset.Icc (X / 2 + 1) X | P m} := by
        intro m hm
        have hm' := Finset.mem_filter.1 hm
        have h_ne_zero_hyp_884 := Finset.mem_Icc.1 hm'.1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        by_cases h : m ≤ X / 2
        · exact Or.inl ⟨⟨h_ne_zero_hyp_884.1, h⟩, hm'.2⟩
        · exact Or.inr ⟨⟨by omega, h_ne_zero_hyp_884.2⟩, hm'.2⟩
      have polynomial_rings_le_of_mvpoly_poly_lem_152 := ih (X / 2) hY
      have mvpoly_poly_ideal_exists_lem_42 := card_abs_le_lem_124 P η l₀ M hη h_step_hyp_33804 hP (X := X) hX
      have h_le_hyp_1738 := combinatorics_graph_le_lem_1390 h_step_hyp_33804 X
      have hcard : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤
          {m ∈ Finset.Icc 1 (X / 2) | P m}.card + {m ∈ Finset.Icc (X / 2 + 1) X | P m}.card := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have h_step_hyp_61424 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      have deriv_coeff_nat_deg_le_lem_6 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η) := by positivity
      calc ({m ∈ Finset.Icc 1 X | P m}.card : ℝ)
          ≤ (20 * (K : ℝ) + 2 * X₀) * ((X / 2 : ℕ) : ℝ) ^ (1 - η) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            linarith
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (3 / 4 * (X : ℝ) ^ (1 - η)) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            gcongr
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (X : ℝ) ^ (1 - η) := by nlinarith

end Arithmetic2.LinearRecurrenceNs154
