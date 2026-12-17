module
public import Proofs.Polynomial.PolyPrimeCoprime3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs3562

theorem eq_of_poly_lem_291 (f : ℤ[X]) : aux_sym_6625 f 1 = 1 := by
  simp [aux_sym_6625]

theorem le_of_poly_lem_96 (f : ℤ[X]) (n : ℕ) : aux_sym_6625 f n ≤ n := by
  unfold aux_sym_6625
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem prod_eq_of_poly_prime_lem (hM : AuxNs1475) (f : ℤ[X]) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    aux_sym_6625 f (∏ p ∈ S, p ^ k) = ∏ p ∈ S, aux_sym_6625 f (p ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [eq_of_poly_lem_291]
  | insert a S ha ih =>
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ k) (∏ p ∈ S, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow k k ?_
      exact (Nat.coprime_primes hpa (hS' p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hM f _ _ hcop, ih hS']

end AuxNs3562

open AuxNs3562 in
theorem aux_lem_7090 (hM : AuxNs1475) (hB : AuxNs1270) (hP : AuxNs612)
    (hL : AuxNs6480) : AuxNs3562 := by
  classical
  intro f k hsep aux_sym_8921 hk
  obtain ⟨u, w, D, hD, h_step_20222⟩ := hB f hsep
  have hf : f ≠ 0 := by
    rintro rfl
    simp at aux_sym_8921
  set E : ℤ := D * f.leadingCoeff with h_step_50942
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_step_27095
  refine ⟨∏ p ∈ P, p ^ k, fun d hd => ?_⟩
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdk : d ^ k = ∏ p ∈ d.primeFactors, p ^ k := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
  have hloc : ∀ p ∈ d.primeFactors,
      aux_sym_6625 f (p ^ k) ≤ (if p ∈ P then p ^ k else 1) * f.natDegree := by
    intro p hp
    have hpp := hprime p hp
    split_ifs with h_step_43532
    · exact (le_of_poly_lem_96 f _).trans (Nat.le_mul_of_pos_right _ aux_sym_8921)
    · have h_step_23960 : ¬ (p : ℤ) ∣ E := by
        intro h
        exact h_step_43532 (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hE⟩)
      have h_step_25156 : ¬ (p : ℤ) ∣ D := fun h => h_step_23960 (h.mul_right _)
      have hnl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => h_step_23960 (h.mul_left _)
      rw [one_mul]
      exact (hL f u w D h_step_20222 p hpp h_step_25156 k hk).trans (hP f p hpp hnl)
  have hsub : (d.primeFactors.filter (· ∈ P)) ⊆ P := fun _ hx => (Finset.mem_filter.mp hx).2
  have hC : ∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k ≤ ∏ p ∈ P, p ^ k := by
    refine Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k
  calc aux_sym_6625 f (d ^ k) = ∏ p ∈ d.primeFactors, aux_sym_6625 f (p ^ k) := by
        rw [hdk, prod_eq_of_poly_prime_lem hM f k _ hprime]
    _ ≤ ∏ p ∈ d.primeFactors, (if p ∈ P then p ^ k else 1) * f.natDegree :=
        Finset.prod_le_prod hloc
    _ = (∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k) * f.natDegree ^ d.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ (∏ p ∈ P, p ^ k) * f.natDegree ^ d.primeFactors.card := Nat.mul_le_mul_right _ hC

end aux_sym_5167.AuxNs6011
