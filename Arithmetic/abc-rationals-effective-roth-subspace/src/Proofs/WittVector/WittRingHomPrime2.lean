import Proofs.WittVector.WittMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly4

noncomputable section

namespace aux_sym_4781

open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079 (witt_coeff_iff_lem_4)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def wittFinsetCoeffDef_5 (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

theorem witt_coeff_eq_lem_33 (n : ℕ) (D : WittVector p S) :
    D * wittFinsetCoeffDef_5 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
    (WittVector.teichmuller p (D.coeff 0)) n
  have e : wittFinsetCoeffDef_5 n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
        WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]; ring
  rw [e]
  linear_combination (-1 : WittVector p S) * h

private theorem witt_coeff_eq_zero_lem_5 (D : WittVector p S) :
    (-(D - WittVector.teichmuller p (D.coeff 0))).coeff 0 = 0 := by
  change WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
  rw [map_neg, map_sub]
  change -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]

private theorem coeff_eq_zero_of_witt_lem_3 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0)
    {n j : ℕ} (hj : j < n) : (E ^ n).coeff j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact aux_sym_6310.WittMvpolyNs16.Z.mul (fun i hi => ih hi) (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) j hj

theorem witt_coeff_lem_4 [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittFinsetCoeffDef_5 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) = 0 := by
    rw [← map_zero (WittVector.truncate n)]
    exact witt_coeff_iff_lem_4.2 fun j hj => by
      rw [WittVector.zero_coeff]
      exact coeff_eq_zero_of_witt_lem_3 (witt_coeff_eq_zero_lem_5 D) hj
  rw [witt_coeff_eq_lem_33, map_sub, hz, sub_zero]

theorem witt_coeff_eq_lem_40 [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ} (hj : j < n) :
    (D * wittFinsetCoeffDef_5 n D).coeff j = (WittVector.teichmuller p (D.coeff 0) ^ n).coeff j :=
  witt_coeff_iff_lem_4.1 (witt_coeff_lem_4 n D) j hj

theorem witt_eq_of_ring_hom_lem_19 {S' : Type} [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (wittFinsetCoeffDef_5 n D) = wittFinsetCoeffDef_5 n (WittVector.map f D) := by
  simp only [wittFinsetCoeffDef_5, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    WittVector.map_teichmuller, WittVector.map_coeff]

theorem witt_eq_lem_18 {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittFinsetCoeffDef_5 n D) = WittVector.truncate m (wittFinsetCoeffDef_5 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := witt_coeff_iff_lem_4.1 h 0 hm
  simp only [wittFinsetCoeffDef_5, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem of_witt_lem_7 {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : aux_sym_6310.aux_sym_3264 Φ 1 m D) : aux_sym_6310.aux_sym_3264 Φ ((n : ℤ) - 1) m (wittFinsetCoeffDef_5 n D) := by
  have ht : aux_sym_6310.aux_sym_3264 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
    aux_sym_6310.aux_sym_3264.aux_sym_8355 (by simpa using hD 0 (Nat.zero_le _))
  have hs : aux_sym_6310.aux_sym_3264 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.aux_sym_191
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact (((aux_sym_6310.aux_sym_3264.aux_sym_62.aux_sym_191.pow k).mul (ht.pow (n - 1 - k))).mul (hs.pow k)).aux_lem_439 (by omega)

end aux_sym_4781
