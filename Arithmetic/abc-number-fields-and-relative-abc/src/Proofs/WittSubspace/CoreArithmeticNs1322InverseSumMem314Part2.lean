import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerCoeffPart2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsWittSubspace328

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem sum_mem_lem_314 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem witt_teichmuller_coeff_eq_lem_12 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittTeichmullerCoeffDef_6 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := sum_mem_lem_314 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h

theorem witt_teichmuller_coeff_eq_zero_lem_4 {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WittJetPolynomials.WittSubspaceNs716.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, WittJetPolynomials.WittSubspaceNs716.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WittJetPolynomials.WittSubspaceNs716.Z.mul ih h1
  exact deriv_coeff_nat_deg_le_lem_6 n j hj

theorem witt_teichmuller_coeff_eq_lem_34 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittTeichmullerCoeffDef_6 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact witt_teichmuller_coeff_eq_zero_lem_4 n D hj
  rw [witt_teichmuller_coeff_eq_lem_12, map_sub, hz, map_zero, sub_zero]

theorem witt_subspace_prop_of_witt_lem_76 {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m D) : WittJetPolynomials.LinearRecurrenceNs54 Φ ((n : ℤ) - 1) m (wittTeichmullerCoeffDef_6 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 h0
  have hs : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.mvpoly_poly_eq_lem_14
  have hneg : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (-1 : WittVector p S) := (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem (Φ := Φ) (m := m)).mvpoly_poly_eq_lem_14
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).core_arithmetic_eq_lem_216 (by omega)

end Inverse

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
