import Proofs.WittVector.WittMvpolyPrime21
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly4

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem finset_sum_eq_lem_17 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem witt_coeff_eq_lem_20 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittPrimeFinsetDef_7 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := finset_sum_eq_lem_17 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h

theorem witt_coeff_eq_zero_lem_3 {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : aux_sym_6310.WittMvpolyNs16.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have aux_sym_5406 : ∀ m : ℕ, aux_sym_6310.WittMvpolyNs16.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact aux_sym_6310.WittMvpolyNs16.Z.mul ih h1
  exact aux_sym_5406 n j hj

theorem witt_coeff_lem_14 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittPrimeFinsetDef_7 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact witt_coeff_eq_zero_lem_3 n D hj
  rw [witt_coeff_eq_lem_20, map_sub, hz, map_zero, sub_zero]

theorem of_witt_lem_42 {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : aux_sym_6310.aux_sym_3264 Φ 1 m D) : aux_sym_6310.aux_sym_3264 Φ ((n : ℤ) - 1) m (wittPrimeFinsetDef_7 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : aux_sym_6310.aux_sym_3264 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := aux_sym_6310.aux_sym_3264.aux_sym_8355 h0
  have hs : aux_sym_6310.aux_sym_3264 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.aux_sym_191
  have hneg : aux_sym_6310.aux_sym_3264 Φ 0 m (-1 : WittVector p S) := (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := Φ) (m := m)).aux_sym_191
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).aux_lem_439 (by omega)

end Inverse

end aux_sym_5167.aux_sym_10678.AuxNs2322
