module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CombinatoricsGraphNs204

open scoped Classical

theorem sum_mem_lem_536 (f : ℤ[X]) (k Y X : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * cardAbsDef_4 f (d ^ k) X =
      ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ),
        (ArithmeticFunction.moebius d : ℝ) := by
  simp only [cardAbsDef_4, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Nat.cast_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem sum_mem_lem_120 (f : ℤ[X]) (k X : ℕ) :
    (cardAbsDef_2 f k X : ℝ) =
      ∑ m ∈ Finset.Icc 1 X, (if IsPrimeNeZeroPred28 k (f.eval ((m : ℕ) : ℤ)) then 1 else 0 : ℝ) := by
  rw [cardAbsDef_2, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

theorem card_abs_sum_le_lem_36 (S : Finset ℕ) :
    |∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)| ≤ (S.filter Squarefree).card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with hd
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

theorem abs_sum_le_lem_62 (k Y : ℕ) (n : ℤ) :
    |∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ n, (ArithmeticFunction.moebius d : ℝ)| ≤ Y := by
  refine (card_abs_sum_le_lem_36 _).trans ?_
  have h : ((Finset.Icc 1 Y).filter (fun d : ℕ => ((d : ℕ) : ℤ) ^ k ∣ n)).filter Squarefree ⊆ Finset.Icc 1 Y :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have := Finset.card_le_card h
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  exact_mod_cast this

theorem artin_galois_prop_of_galois_matrix_lem (hM : CoreArithmeticNs3792) (hS : IsCardAbsNeZeroPred) (k Y : ℕ) (hk : 1 ≤ k) (n : ℤ) :
    |(if IsPrimeNeZeroPred28 k n then 1 else 0 : ℝ) -
        ∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ n, (ArithmeticFunction.moebius d : ℝ)| ≤
      (if n = 0 then (Y : ℝ) else 0) +
        if n ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ n then (2 : ℝ) ^ n.natAbs.primeFactors.card
        else 0 := by
  by_cases hn : n = 0
  · subst hn
    have hP : ¬ IsPrimeNeZeroPred28 k 0 := fun h => h.1 rfl
    simpa [hP] using abs_sum_le_lem_62 k Y 0
  set B := max Y n.natAbs with hB
  set P : ℕ → Prop := fun d => ((d : ℕ) : ℤ) ^ k ∣ n with h_step_hyp_50862
  have h_step_hyp_31388 := hM k n B hk hn (le_max_right _ _)
  have h_eq_hyp_9236 : (if IsPrimeNeZeroPred28 k n then 1 else 0 : ℝ) =
      ∑ d ∈ Finset.Icc 1 B with P d, (ArithmeticFunction.moebius d : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h_step_hyp_31388
    simp only [Int.cast_sum] at this
    calc (if IsPrimeNeZeroPred28 k n then 1 else 0 : ℝ) = ((if IsPrimeNeZeroPred28 k n then 1 else 0 : ℤ) : ℝ) := by
          split_ifs <;> simp
      _ = _ := this.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 B).filter P) (fun d => d ≤ Y)
    (fun d => (ArithmeticFunction.moebius d : ℝ))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((Finset.Icc 1 B).filter P).filter (fun d => d ≤ Y) = (Finset.Icc 1 Y).filter P := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, hp⟩, hY⟩
      exact ⟨⟨h1, hY⟩, hp⟩
    · rintro ⟨⟨h1, hY⟩, hp⟩
      exact ⟨⟨⟨h1, hY.trans (le_max_left _ _)⟩, hp⟩, hY⟩
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152] at hsplit
  set T := ((Finset.Icc 1 B).filter P).filter (fun d => ¬ d ≤ Y) with hT
  have hdiff : (if IsPrimeNeZeroPred28 k n then 1 else 0 : ℝ) -
      ∑ d ∈ Finset.Icc 1 Y with P d, (ArithmeticFunction.moebius d : ℝ) =
      ∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ) := by
    rw [h_eq_hyp_9236, ← hsplit]
    ring
  simp only [h_step_hyp_50862] at hdiff
  rw [hdiff]
  simp only [hn, ite_false, zero_add, ne_eq, not_false_eq_true, true_and]
  have h_step_hyp_29812 : ∀ d ∈ T, Y < d ∧ ((d : ℕ) : ℤ) ^ k ∣ n ∧ d ∈ Finset.Icc 1 B := by
    intro d hd
    simp only [hT, Finset.mem_filter, not_le] at hd
    exact ⟨hd.2, hd.1.2, hd.1.1⟩
  by_cases hex : ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ n
  · simp only [hex, ite_true]
    refine (card_abs_sum_le_lem_36 T).trans ?_
    have hsub : T.filter Squarefree ⊆
        {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n} := by
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      obtain ⟨-, log_height_le_lem_26, hmem⟩ := h_step_hyp_29812 d hd.1
      exact ⟨hmem, hd.2, log_height_le_lem_26⟩
    have h1 := (Finset.card_le_card hsub).trans (hS k n B hk hn)
    exact_mod_cast h1
  · simp only [hex, ite_false]
    have witt_subspace_eq_zero_lem_174 : ∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hY, log_height_le_lem_26, -⟩ := h_step_hyp_29812 d hd
      have hsq : ¬ Squarefree d := fun hsq => hex ⟨d, hY, hsq, log_height_le_lem_26⟩
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp [witt_subspace_eq_zero_lem_174]

theorem card_eq_zero_of_mvpoly_poly_lem (f : ℤ[X]) (hf : f ≠ 0) (X : ℕ) :
    ({m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) = 0}.card) ≤ f.natDegree := by
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  refine Finset.card_le_card_of_injOn (fun m : ℕ => (m : ℤ)) ?_ ?_
  · intro m hm
    obtain ⟨-, hm⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hf).2 hm
  · intro a _ b _ h
    exact Nat.cast_injective h

end CombinatoricsGraphNs204

open CombinatoricsGraphNs204 in
theorem combinatorics_graph_eq_lem_5572 (hM : CoreArithmeticNs3792) (hS : IsCardAbsNeZeroPred) : CombinatoricsGraphNs204 := by
  classical
  intro f k Y X hk hf
  rw [sum_mem_lem_120, sum_mem_lem_536, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun m _ => artin_galois_prop_of_galois_matrix_lem hM hS k Y hk (f.eval ((m : ℕ) : ℤ))).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact_mod_cast card_eq_zero_of_mvpoly_poly_lem f hf X
  · rw [Finset.sum_filter]

end Arithmetic2.LinearRecurrenceNs154
