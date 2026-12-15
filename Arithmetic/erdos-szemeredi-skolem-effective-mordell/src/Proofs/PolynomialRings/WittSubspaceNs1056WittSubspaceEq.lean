module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

private theorem witt_subspace_eq_lem_640 (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic2.Roth.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic2.Roth.wt]

private theorem supp_exists_of_mvpoly_poly_lem_24 {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R} (i : Fin 2)
    (h : ¬ (X i : MvPolynomial (Fin 2) R) ∣ f) : ∃ m ∈ f.support, m i = 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨∑ m ∈ f.support, monomial (m - Finsupp.single i 1) (f.coeff m), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (hc m hm)
  rw [show (X i : MvPolynomial (Fin 2) R) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul, one_mul,
    add_tsub_cancel_of_le hle]

theorem abs_eq_lem_282 : IsMvpolyPolyDvdPred := by
  intro a b δ Φ hD
  rcases hD.mvpoly_poly_ideal_eq_zero_lem_18 with ⟨rfl, rfl⟩ | ⟨h0, h1⟩
  · simp
  · obtain ⟨m, hm, hm0⟩ := supp_exists_of_mvpoly_poly_lem_24 0 h0
    obtain ⟨n, hn, hn1⟩ := supp_exists_of_mvpoly_poly_lem_24 1 h1
    have e1 := hD.iso (mem_support_iff.1 hm)
    have e2 := hD.iso (mem_support_iff.1 hn)
    rw [witt_subspace_eq_lem_640, hm0] at e1
    rw [witt_subspace_eq_lem_640, hn1] at e2
    have hb : b ∣ δ := ⟨m 1, by rw [← e1]; ring⟩
    have ha : a ∣ δ := ⟨n 0, by rw [← e2]; ring⟩
    exact hD.core_arithmetic_eq_of_prime_lem_4.mul_dvd_of_dvd_of_dvd ha hb

end Arithmetic2.Roth.WittSubspaceNs1056
