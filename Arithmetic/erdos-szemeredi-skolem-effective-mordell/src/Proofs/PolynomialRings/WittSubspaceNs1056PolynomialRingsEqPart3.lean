module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

namespace Arithmetic2.Roth.WittSubspaceNs1056

private theorem polynomial_rings_eq_zero_of_poly_lem_6 {R : Type} [CommRing R] [IsDomain R] {u v : R} (hu : u ≠ 0)
    {D : Polynomial R} (hD : D.comp (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0) : D = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have IsPolyCoeffNatDegLePred6 : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 := Polynomial.natDegree_linear hu
  have matrixLinearDef_1242 : (Polynomial.C u * Polynomial.X + Polynomial.C v).leadingCoeff = u := by
    first
      | exact Polynomial.leadingCoeff_linear hu
      | (rw [Polynomial.leadingCoeff, IsPolyCoeffNatDegLePred6]; simp)
  have hlc := Polynomial.leadingCoeff_comp (p := D) (q := Polynomial.C u * Polynomial.X + Polynomial.C v)
    (by rw [IsPolyCoeffNatDegLePred6]; exact one_ne_zero)
  rw [hD, Polynomial.leadingCoeff_zero, matrixLinearDef_1242] at hlc
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr coeff_ne_zero_of_val_lem) (pow_ne_zero _ hu) hlc.symm

private theorem polynomial_rings_dvd_of_prime_lem {R : Type} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem polynomial_rings_eq_lem_2754 : IsPolyPrimeNatDegLePred := by
  classical
  intro p _ a b r T h u v c Q hu h_step_hyp_26658 h_step_hyp_27508 hc j hj
  haveI : DecompositionMonoid (MatrixLinearNs1918 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
  obtain ⟨s, w, n, c', -, hs, h_step_hyp_55558, h_le_hyp_532⟩ := h_step_hyp_26658
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (by rw [hu0]; exact dvd_zero h) dvd_rfl
    exact (hh.pow _).dvd
  have key : (∑ i ∈ Finset.range (T + 1), Polynomial.C (s * c i) * Polynomial.X ^ i -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (u ^ T * c' i) * Polynomial.X ^ i : ArtinGaloisNs444 p) = 0 := by
    apply polynomial_rings_eq_zero_of_poly_lem_6 (v := v) hu0
    simp only [Polynomial.comp, Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hc, ← h_le_hyp_532]
    ring
  have hj' := congrArg (fun P : ArtinGaloisNs444 p => P.coeff j) key
  simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_zero] at hj'
  rw [if_pos (Nat.lt_succ_of_le hj), sub_eq_zero] at hj'
  have log_height_le_lem_26 : h ^ (r - p * j) ∣ s * c j := by
    rw [hj']
    split_ifs
    · exact Dvd.dvd.mul_left (h_step_hyp_55558 j) _
    · exact dvd_zero _
  exact polynomial_rings_dvd_of_prime_lem (r - p * j) hs log_height_le_lem_26

end Arithmetic2.Roth.WittSubspaceNs1056
