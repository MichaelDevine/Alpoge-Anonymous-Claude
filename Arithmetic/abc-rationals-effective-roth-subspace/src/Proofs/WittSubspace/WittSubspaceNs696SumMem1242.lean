import Proofs.WittSubspace.WittSubspaceFieldNsWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs696WittSumMem622

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2

theorem sum_mem_lem_1242 {A : Type*} [CommRing A] (T V : A) {r m : ℕ}
    (hV : V ^ (m + 1) = 0) (h_le_hyp_10594 : m ≤ r) :
    (T + V) ^ r = T ^ (r - m) * ∑ i ∈ Finset.range (m + 1),
        (r.choose i : A) * T ^ (m - i) * V ^ i := by
  rw [add_comm T V, add_pow]
  have hr : r + 1 = (m + 1) + (r - m) := by omega
  rw [hr, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (r - m), V ^ (m + 1 + x) * T ^ (r - (m + 1 + x)) *
      ((r.choose (m + 1 + x) : ℕ) : A) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [pow_add, hV]
    ring
  rw [h2, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hT : T ^ (r - i) = T ^ (r - m) * T ^ (m - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hT]
  ring

theorem witt_teichmuller_coeff_eq_zero_lem_12 : IsWittTeichmullerPrimeLePred := by
  intro p _ S _ _ r m h_le_hyp_10594 u j hj
  have core_arithmetic_eq_lem_15176 : (u - WittVector.teichmuller p (u.coeff 0)).coeff 0 = 0 := witt_teichmuller_coeff_eq_zero_lem_10 u
  have hvm : WittVector.truncate (m + 1) ((u - WittVector.teichmuller p
      (u.coeff 0)) ^ (m + 1)) = 0 :=
    (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate (m + 1) _).mpr
      (fun i hi => coeff_eq_zero_of_witt_lem_8 core_arithmetic_eq_lem_15176 hi))
  rw [map_pow] at hvm
  have key : WittVector.truncate (m + 1) (u ^ r) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          (u.coeff 0) ^ (r - m) * wittTeichmullerCoeffDef_8 p r m u) := by
    rw [show u ^ r = (WittVector.teichmuller p (u.coeff 0) +
        (u - WittVector.teichmuller p (u.coeff 0))) ^ r by
      ring]
    rw [map_pow, map_add, sum_mem_lem_1242 _ _ hvm h_le_hyp_10594, wittTeichmullerCoeffDef_8]
    simp only [map_mul, map_pow, map_sum, map_natCast]
  have h2 := congrArg (fun z : TruncatedWittVector p (m + 1) S =>
      z.coeff ⟨j, Nat.lt_succ_of_le hj⟩) key
  simpa only [WittVector.coeff_truncate] using h2

end ExplicitBounds.WittSubspaceNs696
