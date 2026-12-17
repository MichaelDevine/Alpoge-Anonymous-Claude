import Proofs.WittVector.WittMvpolyPrime6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs4617

theorem iff_of_mvpoly_lem_37 {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def auxDef_7524 (r m : ℕ) (y : AuxNs4792 r) : aux_sym_384 (auxDef_994 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_of_prime_lem_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r) :
    auxDef_8307 p K r m y = X (auxDef_7524 r m y) ^ p ^ m := by
  simp only [auxDef_8307, aux_sym_2528, aeval_X, aux_sym_3790, WittVector.coeff_mk, auxDef_7524, auxDef_994, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end AuxNs4617

open AuxNs4617 in
theorem aux_lem_23292 : AuxNs4617 := by
  intro p _ K _ r m n y N Q hy hQ
  have aux_sym_6589 : Function.Injective fun j => auxDef_7524 r m (y j) := fun i j h =>
    hy (congrArg (fun v : aux_sym_384 (auxDef_994 r m) => v.1.1) h)
  have aux_sym_5406 : ∀ j, auxDef_8307 p K r m (y j) ^ N j = monomial (Finsupp.single (auxDef_7524 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [eq_of_prime_lem_25, ← pow_mul, X_pow_eq_monomial]
  have aux_sym_8200 : (∏ j, auxDef_8307 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (auxDef_7524 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [aux_sym_5406, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, aux_sym_8200, iff_of_mvpoly_lem_37]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, auxDef_7524 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (aux_sym_6589 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, aux_sym_5406, iff_of_mvpoly_lem_37] at hj
    simpa using hj a ha (auxDef_7524 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
