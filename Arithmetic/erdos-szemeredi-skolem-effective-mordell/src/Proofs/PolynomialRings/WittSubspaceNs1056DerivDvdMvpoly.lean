module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem deriv_dvd_of_mvpoly_poly_lem_6 {R : Type*} [CommRing R] {h x : MvPolynomial (Fin 2) R} (m : ℕ)
    (hx : h ^ (m + 1) ∣ x) : h ^ m ∣ pderiv 0 x := by
  obtain ⟨e, rfl⟩ := hx
  have : pderiv 0 (h ^ (m + 1) * e) = h ^ m * (h * pderiv 0 e + ((m : MvPolynomial (Fin 2) R) + 1) * pderiv 0 h * e) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]
  exact dvd_mul_right _ _

theorem polynomial_rings_eq_lem_5888 (h_step_hyp_27522 : IsPrimeNatDegLePred) : IsPrimeEqPred130 := by
  intro p _ a b r h om Q hG hI
  obtain ⟨s, w, n, c, hs, h_coeff_eq_hyp_48, hc, hQ⟩ := hI
  obtain ⟨u, v, g, w', -, -, -, hom⟩ := hG
  haveI : DecompositionMonoid (MatrixLinearNs1918 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
  have hL : ∀ f g : ArtinGaloisNs444 p, mvpolyPolyDerivDef_70 p b (f * g) = mvpolyPolyDerivDef_70 p b f * g + f * mvpolyPolyDerivDef_70 p b g :=
    fun f g => (h_step_hyp_27522 p a b 0 f g).2.2.1
  let CombinatoricsGraphGenNs : ArtinGaloisNs444 p →+ ArtinGaloisNs444 p := AddMonoidHom.mk' (mvpolyPolyDerivDef_70 p b) (fun f g => (h_step_hyp_27522 p a b 0 f g).2.2.2)
  have h_ne_zero_hyp_828 : ∀ x : MatrixLinearNs1918 p, mvpolyPolyDerivDef_70 p b (Polynomial.C x) = Polynomial.C (pderiv 0 x) := by
    intro x
    simp [mvpolyPolyDerivDef_70, Polynomial.sum_C_index, Polynomial.monomial_zero_left]
  have hN1 : mvpolyPolyDerivDef_70 p b 1 = 0 := by simpa using h_ne_zero_hyp_828 1
  have h_exp_hyp_102 : ∀ j : ℕ, mvpolyPolyDerivDef_70 p b (om ^ (j + 1)) = ((j : ArtinGaloisNs444 p) + 1) * om ^ j * mvpolyPolyDerivDef_70 p b om := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hL, ih]
      push_cast
      ring
  set c0 : ℕ → MatrixLinearNs1918 p := fun j => if j ≤ n then c j else 0 with h_step_hyp_19716
  have core_arithmetic_mem_lem_832 : c0 (n + 1) = 0 := by simp [h_step_hyp_19716]
  have hc0 : ∀ j, h ^ (r - p * j) ∣ c0 j := by
    intro j
    by_cases hj : j ≤ n
    · simp only [h_step_hyp_19716, hj, if_true]; exact hc j
    · simp only [h_step_hyp_19716, hj, if_false]; exact dvd_zero _
  have h_ne_zero_hyp_604 : Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
    rw [hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [h_step_hyp_19716, this, if_true]
  have h_step_hyp_25618 : mvpolyPolyDerivDef_70 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.C (pderiv 0 (c0 j)) * om ^ j +
        Polynomial.C (c0 (j + 1)) * ((j : ArtinGaloisNs444 p) + 1) * om ^ j * mvpolyPolyDerivDef_70 p b om) := by
    change CombinatoricsGraphGenNs _ = _
    rw [map_sum]
    simp only [CombinatoricsGraphGenNs, AddMonoidHom.mk'_apply, hL, h_ne_zero_hyp_828]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hN1, core_arithmetic_mem_lem_832]
    simp only [mul_zero, add_zero, map_zero, zero_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_exp_hyp_102]; ring
  refine ⟨s * s, w + w, n, fun j => s * pderiv 0 (c0 j) - pderiv 0 s * c0 j +
    s * (((j : MatrixLinearNs1918 p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)), hs.mul hs, h_coeff_eq_hyp_48.mul_left h_coeff_eq_hyp_48, ?_, ?_⟩
  · intro j
    refine dvd_add (dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left
      (dvd_trans (pow_dvd_pow h (by omega)) (hc0 j)) _)) ?_
    · by_cases hm : r - p * j = 0
      · rw [show r - 1 - p * j = 0 by omega, pow_zero]; exact one_dvd _
      · apply deriv_dvd_of_mvpoly_poly_lem_6
        rw [show r - 1 - p * j + 1 = r - p * j by omega]
        exact hc0 j
    · have hd : h ^ (r - 1 - p * j) ∣ c0 (j + 1) * h ^ (p - 1) := by
        refine dvd_trans ?_ (mul_dvd_mul_right (hc0 (j + 1)) _)
        rw [← pow_add]
        apply pow_dvd_pow
        rw [mul_add, mul_one]
        generalize p * j = q
        omega
      have e : s * (((j : MatrixLinearNs1918 p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)) =
          (s * ((j : MatrixLinearNs1918 p) + 1) * g) * (c0 (j + 1) * h ^ (p - 1)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hd _
  · calc Polynomial.C (s * s) * mvpolyPolyDerivDef_70 p b Q
        = Polynomial.C s * mvpolyPolyDerivDef_70 p b (Polynomial.C s * Q) -
            Polynomial.C (pderiv 0 s) * (Polynomial.C s * Q) := by
          rw [hL, h_ne_zero_hyp_828, map_mul]; ring
      _ = Polynomial.C s * mvpolyPolyDerivDef_70 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) -
            Polynomial.C (pderiv 0 s) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
          rw [h_ne_zero_hyp_604]
      _ = _ := by
          rw [h_step_hyp_25618, hom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one]
          ring

end Arithmetic2.Roth.WittSubspaceNs1056
