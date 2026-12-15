module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1700CoreArithmeticLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs10
variable (ω : ConvexMeasureNs10)

theorem prime_sum_le_lem_28 {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  exact CoreArithmeticNs2068.prime_sum_le_lem_28 ω h

theorem ConvexMeasureNs2124.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.ConvexMeasureNs2124 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.ConvexMeasureNs2124 ε' Q' := by
  exact CoreArithmeticNs2068.ConvexMeasureNs2124.mono ω h hε hQ

theorem matrix_linear_eq_lem_1110 {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.ConvexMeasureNs2124 0 Q := by
  exact CoreArithmeticNs2068.matrix_linear_eq_lem_1110 ω h

theorem ConvexMeasureNs2124.core_arithmetic_eq_lem_264 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.ConvexMeasureNs2124 ε Q) (h' : ω.ConvexMeasureNs2124 ε' Q') :
    ω.ConvexMeasureNs2124 (ε + ε') fun P => Q P ∧ Q' P := by
  exact CoreArithmeticNs2068.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h h'

theorem matrix_linear_mem_lem_1724 {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.ConvexMeasureNs2124 (ε i) (Q i)) : ω.ConvexMeasureNs2124 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  exact CoreArithmeticNs2068.matrix_linear_mem_lem_1724 ω s ε Q h

theorem core_arithmetic_lt_of_log_prime_lem (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {B K : ℝ} (hK : 0 < K)
    (hB : ∑ P ∈ ω.S, f P * Real.log P ≤ B) : ω.ConvexMeasureNs2124 (B / (K * ω.Λ)) fun P => f P < K := by
  classical
  unfold ConvexMeasureNs2124
  have h_le_hyp_94 : 0 < K * ω.Λ := mul_pos hK ω.val_fld_550
  have diff_on_diff_exists_lem_8 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  refine le_trans (Finset.sum_le_sum (g := fun P => f P * Real.log P / (K * ω.Λ)) fun P hP => ?_) ?_
  · rw [Finset.mem_filter] at hP
    have hfK : K ≤ f P := not_lt.mp hP.2
    calc ω.w P ≤ Real.log P / ω.Λ := ω.log_card_sum_le_lem_54 P hP.1
      _ = K * Real.log P / (K * ω.Λ) := by field_simp
      _ ≤ f P * Real.log P / (K * ω.Λ) := by gcongr
  · rw [← Finset.sum_div]
    gcongr
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hB
    intro P _ _
    exact mul_nonneg (hf P) (diff_on_diff_exists_lem_8 P)

theorem ConvexMeasureNs2124.exists {ε : ℝ} {Q : Nat.Primes → Prop} (h : ω.ConvexMeasureNs2124 ε Q) (hε : ε < 1) : ∃ P ∈ ω.S, Q P := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  unfold ConvexMeasureNs2124 at h
  rw [Finset.filter_true_of_mem (fun P hP => coeff_ne_zero_of_val_lem P hP), ω.artin_galois_eq_of_sum_lem_26] at h
  linarith

theorem ConvexMeasureNs2124.sum_exists_lem_116 {ε B : ℝ} {Q : Nat.Primes → Prop} (h : ω.ConvexMeasureNs2124 ε Q) (hε : ε < 1)
    (g : Nat.Primes → ℝ) (hg : ∀ P, 0 ≤ g P) (hB : ∑ P ∈ ω.S, ω.w P * g P ≤ B) :
    ∃ P ∈ ω.S, Q P ∧ g P ≤ B / (1 - ε) := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  unfold ConvexMeasureNs2124 at h
  have hsplit := Finset.sum_filter_add_sum_filter_not ω.S Q ω.w
  rw [ω.artin_galois_eq_of_sum_lem_26] at hsplit
  have h_step_hyp_23802 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε := by convert h
  have h_step_hyp_58940 : 1 - ε ≤ ∑ P ∈ ω.S.filter Q, ω.w P := by linarith
  have h_le_hyp_3760 : 0 < 1 - ε := by linarith
  have hsub : ∑ P ∈ ω.S.filter Q, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (ω.nonneg P) (hg P)
  rcases lt_or_ge B 0 with hB0 | hB0
  · have : 0 ≤ ∑ P ∈ ω.S, ω.w P * g P := Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)
    linarith
  · obtain ⟨P₀, hP₀, hw₀⟩ : ∃ P ∈ ω.S.filter Q, 0 < ω.w P := by
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      have : ∑ P ∈ ω.S.filter Q, ω.w P ≤ 0 := Finset.sum_nonpos core_arithmetic_eq_lem_7230
      linarith
    have hlt : ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) < ∑ P ∈ ω.S.filter Q, ω.w P * g P := by
      apply Finset.sum_lt_sum
      · intro P hP
        rw [Finset.mem_filter] at hP
        exact mul_le_mul_of_nonneg_left (coeff_ne_zero_of_val_lem P hP.1 hP.2).le (ω.nonneg P)
      · refine ⟨P₀, hP₀, ?_⟩
        rw [Finset.mem_filter] at hP₀
        exact mul_lt_mul_of_pos_left (coeff_ne_zero_of_val_lem P₀ hP₀.1 hP₀.2) hw₀
    have hc : B ≤ ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) := by
      rw [← Finset.sum_mul]
      calc B = (1 - ε) * (B / (1 - ε)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h_step_hyp_58940 (div_nonneg hB0 h_le_hyp_3760.le)
    linarith

theorem log_prime_sum_iff_lem_4 {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  exact CoreArithmeticNs2068.log_prime_sum_iff_lem_4 ω h

end ConvexMeasureNs10

theorem log_prime_sum_iff_lem_2 {x : ℝ} (hx : 10 ^ 6 ≤ x) : ∃ ω : ConvexMeasureNs10,
    ω.S = IsPrimeLePred18 x (4 * x) ∧ ω.Λ = ∑ P ∈ IsPrimeLePred18 x (4 * x), Real.log P ∧ x ≤ ω.Λ ∧
    (∀ P ∈ ω.S, ω.w P = Real.log P / ω.Λ) ∧ ω.ConvexMeasureNs78 x (4 * x) ∧
    ∀ (ε : ℝ) (Q : Nat.Primes → Prop), ω.ConvexMeasureNs2124 ε Q ↔ CoreArithmeticNs3990 x (4 * x) ε Q := by
  classical
  set Λ₀ := ∑ P ∈ IsPrimeLePred18 x (4 * x), Real.log P with h_le_hyp_13046
  have diff_on_diff_exists_lem_8 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hmem : ∀ P : Nat.Primes, P ∈ IsPrimeLePred18 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primeDef_222 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primeDef_222 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : Λ₀ = ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
      Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  have h_sum_hyp_258 : x ≤ Λ₀ := by
    rw [heq]
    exact AnalyticZeroFree.CoreArithmeticNs1700.log_prime_sum_le_lem_36 hx
  have h_lt_hyp_2188 : 0 < Λ₀ := by linarith
  refine ⟨⟨IsPrimeLePred18 x (4 * x), fun P => if P ∈ IsPrimeLePred18 x (4 * x) then Real.log P / Λ₀ else 0, Λ₀, h_lt_hyp_2188,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, h_sum_hyp_258, ?_, ?_, ?_⟩
  · intro P hP
    rw [hmem] at hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith [hP.2]
    exact_mod_cast h7
  · intro P
    split_ifs
    · exact div_nonneg (diff_on_diff_exists_lem_8 P) h_lt_hyp_2188.le
    · exact le_refl 0
  · intro P hP
    rw [if_neg hP]
  · show ∑ P ∈ IsPrimeLePred18 x (4 * x), (if P ∈ IsPrimeLePred18 x (4 * x) then Real.log P / Λ₀ else 0) = 1
    rw [Finset.sum_ite_of_true (fun P hP => hP), ← Finset.sum_div, ← h_le_hyp_13046, div_self h_lt_hyp_2188.ne']
  · intro P hP
    rw [if_pos hP]
  · intro P hP
    exact if_pos hP
  · intro P hP
    rw [hmem] at hP
    refine ⟨hP.2, ?_⟩
    have h1 : (P : ℕ) ≤ ⌊4 * x⌋₊ := by omega
    have h2 : ((P : ℕ) : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ 4 * x by linarith)
    linarith
  · intro ε Q
    unfold ConvexMeasureNs10.ConvexMeasureNs2124 CoreArithmeticNs3990
    show ∑ P ∈ (IsPrimeLePred18 x (4 * x)).filter (fun P => ¬ Q P),
        (if P ∈ IsPrimeLePred18 x (4 * x) then Real.log P / Λ₀ else 0) ≤ ε ↔
      ∑ P ∈ (IsPrimeLePred18 x (4 * x)).filter (fun P => ¬ Q P), Real.log P ≤ ε * Λ₀
    rw [Finset.sum_ite_of_true (fun P hP => (Finset.mem_filter.mp hP).1), ← Finset.sum_div,
      div_le_iff₀ h_lt_hyp_2188]

end AnalyticZeroFree
