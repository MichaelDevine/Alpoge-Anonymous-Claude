import Proofs.MvPolynomial.MvpolyDetLinearMap
import Proofs.MvPolynomial.MvpolySubalgebraPrimeIff2

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem mvpoly_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K, G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem aux_lem_11737 : primeDef_47 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : aux_sym_384 (auxDef_2553 r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < auxDef_2553 r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : aux_sym_384 (auxDef_2553 r n)) 1) F = 0 := h _ rfl
    rw [← aux_sym_9444.finsupp_lem_12 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    aux_sym_9444.of_mvpoly_lem_396 (mvpoly_eq_zero_of_finsupp_lem (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := mvpoly_eq_of_prime_lem_3 F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end aux_sym_5167.aux_sym_9444
