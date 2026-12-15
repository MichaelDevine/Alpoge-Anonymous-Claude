import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsWittSubspace328

noncomputable section

namespace ExplicitBounds

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882 (witt_coeff_iff_lem_8)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def wittTeichmullerCoeffDef_4 (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

theorem witt_teichmuller_coeff_eq_lem_32 (n : ℕ) (D : WittVector p S) :
    D * wittTeichmullerCoeffDef_4 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
    (WittVector.teichmuller p (D.coeff 0)) n
  have e : wittTeichmullerCoeffDef_4 n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
        WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]; ring
  rw [e]
  linear_combination (-1 : WittVector p S) * h

private theorem witt_teichmuller_coeff_eq_zero_lem_6 (D : WittVector p S) :
    (-(D - WittVector.teichmuller p (D.coeff 0))).coeff 0 = 0 := by
  change WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
  rw [map_neg, map_sub]
  change -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]

private theorem coeff_eq_zero_of_witt_lem_6 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0)
    {n j : ℕ} (hj : j < n) : (E ^ n).coeff j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact WittJetPolynomials.WittSubspaceNs716.Z.mul (fun i hi => ih hi) (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) j hj

theorem witt_teichmuller_coeff_eq_lem_4 [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittTeichmullerCoeffDef_4 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) = 0 := by
    rw [← map_zero (WittVector.truncate n)]
    exact witt_coeff_iff_lem_8.2 fun j hj => by
      rw [WittVector.zero_coeff]
      exact coeff_eq_zero_of_witt_lem_6 (witt_teichmuller_coeff_eq_zero_lem_6 D) hj
  rw [witt_teichmuller_coeff_eq_lem_32, map_sub, hz, sub_zero]

theorem witt_teichmuller_coeff_eq_lem_46 [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ} (hj : j < n) :
    (D * wittTeichmullerCoeffDef_4 n D).coeff j = (WittVector.teichmuller p (D.coeff 0) ^ n).coeff j :=
  witt_coeff_iff_lem_8.1 (witt_teichmuller_coeff_eq_lem_4 n D) j hj

theorem witt_eq_lem_214 {S' : Type} [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (wittTeichmullerCoeffDef_4 n D) = wittTeichmullerCoeffDef_4 n (WittVector.map f D) := by
  simp only [wittTeichmullerCoeffDef_4, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    WittVector.map_teichmuller, WittVector.map_coeff]

theorem witt_eq_lem_122 {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittTeichmullerCoeffDef_4 n D) = WittVector.truncate m (wittTeichmullerCoeffDef_4 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := witt_coeff_iff_lem_8.1 h 0 hm
  simp only [wittTeichmullerCoeffDef_4, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem witt_subspace_prop_of_witt_lem_14 {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m D) : WittJetPolynomials.LinearRecurrenceNs54 Φ ((n : ℤ) - 1) m (wittTeichmullerCoeffDef_4 n D) := by
  have ht : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
    WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (by simpa using hD 0 (Nat.zero_le _))
  have hs : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.mvpoly_poly_eq_lem_14
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact (((WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14.pow k).mul (ht.pow (n - 1 - k))).mul (hs.pow k)).core_arithmetic_eq_lem_216 (by omega)

end ExplicitBounds
