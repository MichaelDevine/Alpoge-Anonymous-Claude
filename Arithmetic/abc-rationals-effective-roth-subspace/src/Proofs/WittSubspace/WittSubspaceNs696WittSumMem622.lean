import Proofs.WittSubspace.WittSubspaceNs696WittWittTeichmullerCoeff
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
theorem sum_mem_lem_622 {R : Type*} [CommRing R] (y t : R) (n : ℕ) :
    y * ∑ i ∈ Finset.range n, t ^ (n - 1 - i) * (-(y - t)) ^ i = t ^ n - (-(y - t)) ^ n := by
  have h := geom_sum₂_mul (-(y - t)) t n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ^ (n - 1 - i)) ((-(y - t)) ^ i))]
  linear_combination (-1 : R) * h

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem witt_teichmuller_coeff_eq_zero_lem_10 (y : WittVector p S) :
    (y - WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0 := by
  change WittVector.constantCoeff (y - WittVector.teichmuller p (y.coeff 0)) = 0
  rw [map_sub]
  change y.coeff 0 - (WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self]

theorem witt_coeff_exists_lem {x : WittVector p S} (hx : x.coeff 0 =
    0) : (-x).coeff 0 = 0 := by
  change WittVector.constantCoeff (-x) = 0
  rw [map_neg]
  change -(x.coeff 0) = 0
  rw [hx, neg_zero]

theorem witt_eq_of_coeff_lem_4 {v : WittVector p S} (core_arithmetic_eq_lem_15176 : v.coeff 0 = 0) :
    ∃ w : WittVector p S, v = WittVector.verschiebung w := by
  refine ⟨WittVector.mk p (fun i => v.coeff (i + 1)), ?_⟩
  ext i
  cases i with
  | zero => rw [core_arithmetic_eq_lem_15176, WittVector.verschiebung_coeff_zero]
  | succ i => rw [WittVector.verschiebung_coeff_succ]; rfl

theorem witt_exists_of_coeff_lem_6 [CharP S p] {v : WittVector p S} (core_arithmetic_eq_lem_15176 : v.coeff 0 = 0)
    (k : ℕ) : ∃ z : WittVector p S, v ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨w, rfl⟩ := witt_eq_of_coeff_lem_4 core_arithmetic_eq_lem_15176
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] w, ?_⟩
    rw [pow_succ, hz, ← WittVector.iterate_verschiebung_mul z w k 1]
    rfl

theorem coeff_eq_zero_of_witt_lem_8 [CharP S p] {v : WittVector p S} (core_arithmetic_eq_lem_15176 : v.coeff 0 = 0)
    {k j : ℕ} (hj : j < k) : (v ^ k).coeff j = 0 := by
  obtain ⟨z, hz⟩ := witt_exists_of_coeff_lem_6 core_arithmetic_eq_lem_15176 k
  rw [hz]
  exact WittVector.iterate_verschiebung_coeff_eq_zero z hj

theorem coeff_eq_of_witt_lem_42 (a b : WittVector p S) (n : ℕ) (hb : ∀ i < n, b.coeff i = 0)
    {j : ℕ} (hj : j < n) : (a - b).coeff j = a.coeff j := by
  have hb' : WittVector.truncate n b = 0 := (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate n
      b).mpr hb)
  have h1 : WittVector.truncate n (a - b) = WittVector.truncate n a := by
      rw [map_sub, hb', sub_zero]
  have h2 := congrArg (fun z : TruncatedWittVector p n S => z.coeff ⟨j, hj⟩) h1
  simpa only [WittVector.coeff_truncate] using h2

end Witt

theorem witt_teichmuller_coeff_eq_zero_lem_8 : IsWittTeichmullerPrimeLtPred2 := by
  intro p _ S _ _ n y j hj
  have core_arithmetic_eq_lem_15176 : (-(y - WittVector.teichmuller p (y.coeff 0))).coeff 0 = 0 :=
    witt_coeff_exists_lem (witt_teichmuller_coeff_eq_zero_lem_10 y)
  rw [wittTeichmullerCoeffDef_2, sum_mem_lem_622]
  exact coeff_eq_of_witt_lem_42 _ _ n (fun i hi => coeff_eq_zero_of_witt_lem_8 core_arithmetic_eq_lem_15176 hi) hj

end ExplicitBounds.WittSubspaceNs696
