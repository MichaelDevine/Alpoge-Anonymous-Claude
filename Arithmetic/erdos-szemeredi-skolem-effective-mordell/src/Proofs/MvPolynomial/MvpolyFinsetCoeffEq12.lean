module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

private theorem finsupp_eq_lem_31 (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt]

private theorem eq_zero_of_mvpoly_lem_41 {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R} (i : Fin 2)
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

theorem aux_lem_5347 : mvpolyDef_132 := by
  intro a b δ Φ hD
  rcases hD.aux_sym_9431 with ⟨rfl, rfl⟩ | ⟨h0, h1⟩
  · simp
  · obtain ⟨m, hm, hm0⟩ := eq_zero_of_mvpoly_lem_41 0 h0
    obtain ⟨n, hn, hn1⟩ := eq_zero_of_mvpoly_lem_41 1 h1
    have e1 := hD.iso (mem_support_iff.1 hm)
    have e2 := hD.iso (mem_support_iff.1 hn)
    rw [finsupp_eq_lem_31, hm0] at e1
    rw [finsupp_eq_lem_31, hn1] at e2
    have hb : b ∣ δ := ⟨m 1, by rw [← e1]; ring⟩
    have ha : a ∣ δ := ⟨n 0, by rw [← e2]; ring⟩
    exact hD.aux_sym_1175.mul_dvd_of_dvd_of_dvd ha hb

end aux_sym_5167.AuxNs191.aux_sym_9507
