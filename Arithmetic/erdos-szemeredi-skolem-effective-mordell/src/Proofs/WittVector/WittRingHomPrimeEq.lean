module
public import Proofs.WittVector.WittMvpolyMatrix46

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

theorem finset_sum_eq_lem_50 {R : Type*} [CommRing R] (y t : R) (n : ℕ) :
    y * ∑ i ∈ Finset.range n, t ^ (n - 1 - i) * (-(y - t)) ^ i = t ^ n - (-(y - t)) ^ n := by
  have h := geom_sum₂_mul (-(y - t)) t n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ^ (n - 1 - i)) ((-(y - t)) ^ i))]
  linear_combination (-1 : R) * h

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem witt_coeff_eq_zero_lem_6 (y : WittVector p S) :
    (y - WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0 := by
  change WittVector.constantCoeff (y - WittVector.teichmuller p (y.coeff 0)) = 0
  rw [map_sub]
  change y.coeff 0 - (WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self]

theorem coeff_eq_zero_of_witt_lem_5 {x : WittVector p S} (hx : x.coeff 0 = 0) : (-x).coeff 0 = 0 := by
  change WittVector.constantCoeff (-x) = 0
  rw [map_neg]
  change -(x.coeff 0) = 0
  rw [hx, neg_zero]

theorem witt_eq_of_coeff_lem {v : WittVector p S} (aux_sym_6589 : v.coeff 0 = 0) :
    ∃ w : WittVector p S, v = WittVector.verschiebung w := by
  refine ⟨WittVector.mk p (fun i => v.coeff (i + 1)), ?_⟩
  ext i
  cases i with
  | zero => rw [aux_sym_6589, WittVector.verschiebung_coeff_zero]
  | succ i => rw [WittVector.verschiebung_coeff_succ]; rfl

theorem witt_eq_of_coeff_lem_10 [CharP S p] {v : WittVector p S} (aux_sym_6589 : v.coeff 0 = 0)
    (k : ℕ) : ∃ z : WittVector p S, v ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨w, rfl⟩ := witt_eq_of_coeff_lem aux_sym_6589
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] w, ?_⟩
    rw [pow_succ, hz, ← WittVector.iterate_verschiebung_mul z w k 1]
    rfl

theorem coeff_eq_zero_of_witt_lem_4 [CharP S p] {v : WittVector p S} (aux_sym_6589 : v.coeff 0 = 0)
    {k j : ℕ} (hj : j < k) : (v ^ k).coeff j = 0 := by
  obtain ⟨z, hz⟩ := witt_eq_of_coeff_lem_10 aux_sym_6589 k
  rw [hz]
  exact WittVector.iterate_verschiebung_coeff_eq_zero z hj

theorem coeff_eq_of_witt_lem_17 (a b : WittVector p S) (n : ℕ) (hb : ∀ i < n, b.coeff i = 0)
    {j : ℕ} (hj : j < n) : (a - b).coeff j = a.coeff j := by
  have hb' : WittVector.truncate n b = 0 := (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate n b).mpr hb)
  have h1 : WittVector.truncate n (a - b) = WittVector.truncate n a := by rw [map_sub, hb', sub_zero]
  have h2 := congrArg (fun z : TruncatedWittVector p n S => z.coeff ⟨j, hj⟩) h1
  simpa only [WittVector.coeff_truncate] using h2

end Witt

theorem aux_lem_24463 : wittPrimeCoeffDef_26 := by
  intro p _ S _ _ n y j hj
  have aux_sym_6589 : (-(y - WittVector.teichmuller p (y.coeff 0))).coeff 0 = 0 :=
    coeff_eq_zero_of_witt_lem_5 (witt_coeff_eq_zero_lem_6 y)
  rw [wittFinsetCoeffDef_3, finset_sum_eq_lem_50]
  exact coeff_eq_of_witt_lem_17 _ _ n (fun i hi => coeff_eq_zero_of_witt_lem_4 aux_sym_6589 hi) hj

end aux_sym_5167.AuxNs191.AuxNs380
