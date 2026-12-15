module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

namespace CoreArithmeticNs2364

theorem prod_le_lem_164 (n k : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ k ≤ n ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)) k

end CoreArithmeticNs2364

open CombinatoricsGraphNs542 CoreArithmeticNs2364 in
theorem core_arithmetic_prop_lem_3768 (hM : CombinatoricsGraphNs198) (hB : CoreArithmeticNs1048) (hP : CombinatoricsGraphNs66)
    (hL : CombinatoricsGraphNs1020) : CoreArithmeticNs2364 := by
  classical
  intro f H k hsep IsPolyCoeffNatDegLePred6 hH hk d hd
  obtain ⟨u, w, D, hD, h_prod_le_hyp_10, h_step_hyp_22856⟩ := hB f hsep IsPolyCoeffNatDegLePred6 H hH
  have hf : f ≠ 0 := by
    rintro rfl
    simp at IsPolyCoeffNatDegLePred6
  set E : ℤ := D * f.leadingCoeff with h_step_hyp_57566
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_step_hyp_30688
  have h_le_hyp_8260 : E.natAbs ≤ discrNatDegAbsDef f.natDegree H * H := by
    have h1 : (D.natAbs : ℤ) ≤ discrNatDegAbsDef f.natDegree H := by rwa [Int.natCast_natAbs]
    have h2 : (f.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [Int.natCast_natAbs]
      exact hH _
    rw [h_step_hyp_57566, Int.natAbs_mul]
    exact Nat.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
  have h_abs_le_hyp_186 : ∏ p ∈ P, p ^ k ≤ coreArithmeticDef_1260 f.natDegree H k :=
    (prod_le_lem_164 _ k (Int.natAbs_ne_zero.mpr hE)).trans (Nat.pow_le_pow_left h_le_hyp_8260 k)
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
    _ ≤ coreArithmeticDef_1260 f.natDegree H k * f.natDegree ^ d.primeFactors.card :=
        Nat.mul_le_mul_right _ (hC.trans h_abs_le_hyp_186)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
