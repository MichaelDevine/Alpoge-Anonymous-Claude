module
public import Proofs.Polynomial.PolyFinsetCard9
public import Proofs.Polynomial.PolyPrimeCoprimeEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

namespace AuxNs4025

theorem prod_le_lem_40 (n k : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ k ≤ n ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)) k

end AuxNs4025

open AuxNs3562 AuxNs4025 in
theorem aux_lem_32051 (hM : AuxNs1475) (hB : AuxNs1921) (hP : AuxNs612)
    (hL : AuxNs6480) : AuxNs4025 := by
  classical
  intro f H k hsep aux_sym_8921 hH hk d hd
  obtain ⟨u, w, D, hD, h_step_19628, h_step_20222⟩ := hB f hsep aux_sym_8921 H hH
  have hf : f ≠ 0 := by
    rintro rfl
    simp at aux_sym_8921
  set E : ℤ := D * f.leadingCoeff with h_step_50942
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_step_27095
  have h_step_29637 : E.natAbs ≤ aux_sym_8815 f.natDegree H * H := by
    have h1 : (D.natAbs : ℤ) ≤ aux_sym_8815 f.natDegree H := by rwa [Int.natCast_natAbs]
    have h2 : (f.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [Int.natCast_natAbs]
      exact hH _
    rw [h_step_50942, Int.natAbs_mul]
    exact Nat.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
  have h_step_39703 : ∏ p ∈ P, p ^ k ≤ auxDef_6022 f.natDegree H k :=
    (prod_le_lem_40 _ k (Int.natAbs_ne_zero.mpr hE)).trans (Nat.pow_le_pow_left h_step_29637 k)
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
    _ ≤ auxDef_6022 f.natDegree H k * f.natDegree ^ d.primeFactors.card :=
        Nat.mul_le_mul_right _ (hC.trans h_step_39703)

end aux_sym_5167.AuxNs6011.AuxNs3439
