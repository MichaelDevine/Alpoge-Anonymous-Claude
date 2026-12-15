import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44
import Proofs.CoreArithmetic.CoreArithmeticNs3364PrimeProdLe

noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

def IsCombinatoricsGraphLePred44 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (IsDisjointAbsPrimeEventuallyPred J : ℝ)

def IsLogPrimeCardLePred : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (IsDisjointAbsPrimeEventuallyPred J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primeDef_146 J) \ B).card ∧
    ∀ P ∈ primeDef_146 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧
      ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J

def IsCardEqPred : Prop := IsCombinatoricsGraphLePred44 → IsLogPrimeCardLePred

private theorem prime_card_le_lem_14 (J : ℝ) : (primeDef_146 J).card = IsDisjointAbsPrimeEventuallyPred J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [IsDisjointAbsPrimeEventuallyPred, Finset.filter_filter])

private theorem core_arithmetic_le_of_prime_lem_44 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primeDef_146 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩

theorem combinatorics_graph_le_lem_274 : IsCombinatoricsGraphLePred44 := by
  intro J matrix_eq_zero_lem_168
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ (le_trans (by norm_num) matrix_eq_zero_lem_168)
  set m := ⌊J ^ 10⌋₊
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub : PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3364.IsPrimeProdLePred m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁ : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂ : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3364.card_le_lem_146 matrix_eq_zero_lem_168 (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem combinatorics_graph_le_lem_80 : IsCardEqPred := by
  intro hW J matrix_eq_zero_lem_168 B hB
  have h₁ : (1 : ℝ) ≤ J := le_trans (by norm_num) matrix_eq_zero_lem_168
  have h_lt_hyp_822 : (0 : ℝ) < J ^ 10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr : (IsDisjointAbsPrimeEventuallyPred J : ℝ) ≤ ((primeDef_146 J \ B).card : ℝ) + B.card := by
      rw [← prime_card_le_lem_14]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄ : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅ : 3 * J ^ 5 ≤ J ^ 9 :=
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := by gcongr
        _ = J ^ 9 := by ring
    linarith [hW J matrix_eq_zero_lem_168]
  · obtain ⟨hc, hA, hB₂⟩ := core_arithmetic_le_of_prime_lem_44 hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P : ℕ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log (h_lt_hyp_822.trans_le hA) hB₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul two_ne_zero h_lt_hyp_822.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11 * Real.log J := by linarith

end ExplicitBounds
