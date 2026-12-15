module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerPrime
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open WittJetPolynomials Arithmetic2.WittSubspaceWeightNs10.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_eq_of_witt_lem_32 {n : ℕ} (a x : WittVector p S) (hx : WittSubspaceNs716.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem witt_teichmuller_coeff_eq_lem_24 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : WittSubspaceNs716.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact WittSubspaceNs716.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem witt_teichmuller_coeff_eq_lem_12 (n : ℕ) (D : WittVector p S) :
    D * wittTeichmullerCoeffDef_6 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : wittTeichmullerCoeffDef_6 n D = ∑ k ∈ Finset.range n, (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold wittTeichmullerCoeffDef_6
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0))) (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

open Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322 in
theorem Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_teichmuller_coeff_eq_zero_lem : Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.IsWittTeichmullerPrimeEqPred := by
  intro p _ S _ _ n D j hj
  rw [witt_teichmuller_coeff_eq_lem_12, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeff_eq_of_witt_lem_32 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WittJetPolynomials.WittSubspaceNs716.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (witt_teichmuller_coeff_eq_lem_24 hE n)
