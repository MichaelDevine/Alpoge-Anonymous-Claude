module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CombinatoricsGraphNs542

theorem combinatorics_graph_le_lem_2970 (f : ℤ[X]) : abelianHeightsDef_528 f 1 = 1 := by
  simp [abelianHeightsDef_528]

theorem prime_card_prod_le_lem (f : ℤ[X]) (n : ℕ) : abelianHeightsDef_528 f n ≤ n := by
  unfold abelianHeightsDef_528
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem prod_mem_of_prime_lem_28 (hM : CombinatoricsGraphNs198) (f : ℤ[X]) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    abelianHeightsDef_528 f (∏ p ∈ S, p ^ k) = ∏ p ∈ S, abelianHeightsDef_528 f (p ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [combinatorics_graph_le_lem_2970]
  | insert a S ha ih =>
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ k) (∏ p ∈ S, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow k k ?_
      exact (Nat.coprime_primes hpa (hS' p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hM f _ _ hcop, ih hS']

end CombinatoricsGraphNs542

open CombinatoricsGraphNs542 in
theorem combinatorics_graph_prop_lem_326 (hM : CombinatoricsGraphNs198) (hB : CoreArithmeticNs666) (hP : CombinatoricsGraphNs66)
    (hL : CombinatoricsGraphNs1020) : CombinatoricsGraphNs542 := by
  classical
  intro f k hsep IsPolyCoeffNatDegLePred6 hk
  obtain ⟨u, w, D, hD, h_step_hyp_22856⟩ := hB f hsep
  have hf : f ≠ 0 := by
    rintro rfl
    simp at IsPolyCoeffNatDegLePred6
  set E : ℤ := D * f.leadingCoeff with h_step_hyp_57566
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_step_hyp_30688
  refine ⟨∏ p ∈ P, p ^ k, fun d hd => ?_⟩
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdk : d ^ k = ∏ p ∈ d.primeFactors, p ^ k := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
  have hloc : ∀ p ∈ d.primeFactors,
      abelianHeightsDef_528 f (p ^ k) ≤ (if p ∈ P then p ^ k else 1) * f.natDegree := by
    intro p hp
    have hpp := hprime p hp
    split_ifs with h_step_hyp_49208
    · exact (prime_card_prod_le_lem f _).trans (Nat.le_mul_of_pos_right _ IsPolyCoeffNatDegLePred6)
    · have h_le_hyp_6690 : ¬ (p : ℤ) ∣ E := by
        intro h
        exact h_step_hyp_49208 (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hE⟩)
      have h_le_hyp_7018 : ¬ (p : ℤ) ∣ D := fun h => h_le_hyp_6690 (h.mul_right _)
      have hnl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => h_le_hyp_6690 (h.mul_left _)
      rw [one_mul]
      exact (hL f u w D h_step_hyp_22856 p hpp h_le_hyp_7018 k hk).trans (hP f p hpp hnl)
  have hsub : (d.primeFactors.filter (· ∈ P)) ⊆ P := fun _ hx => (Finset.mem_filter.mp hx).2
  have hC : ∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k ≤ ∏ p ∈ P, p ^ k := by
    refine Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k
  calc abelianHeightsDef_528 f (d ^ k) = ∏ p ∈ d.primeFactors, abelianHeightsDef_528 f (p ^ k) := by
        rw [hdk, prod_mem_of_prime_lem_28 hM f k _ hprime]
    _ ≤ ∏ p ∈ d.primeFactors, (if p ∈ P then p ^ k else 1) * f.natDegree :=
        Finset.prod_le_prod hloc
    _ = (∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k) * f.natDegree ^ d.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ (∏ p ∈ P, p ^ k) * f.natDegree ^ d.primeFactors.card := Nat.mul_le_mul_right _ hC

end Arithmetic2.LinearRecurrenceNs154
