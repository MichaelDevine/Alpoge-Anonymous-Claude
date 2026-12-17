module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem mvpoly_lem_289 {R : Type*} [CommRing R] {h x : MvPolynomial (Fin 2) R} (m : ℕ)
    (hx : h ^ (m + 1) ∣ x) : h ^ m ∣ pderiv 0 x := by
  obtain ⟨e, rfl⟩ := hx
  have : pderiv 0 (h ^ (m + 1) * e) = h ^ m * (h * pderiv 0 e + ((m : MvPolynomial (Fin 2) R) + 1) * pderiv 0 h * e) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]
  exact dvd_mul_right _ _

theorem aux_lem_26337 (h_step_24345 : polyPrimeDef_10) : primeDef_186 := by
  intro p _ a b r h om Q hG hI
  obtain ⟨s, w, n, c, hs, h_step_45126, hc, hQ⟩ := hI
  obtain ⟨u, v, g, w', -, -, -, hom⟩ := hG
  haveI : DecompositionMonoid (aux_sym_7579 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (aux_sym_7579 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (aux_sym_7579 p); exact inferInstance)
  have hL : ∀ f g : aux_sym_1448 p, mvpolyPolySumDef_10 p b (f * g) = mvpolyPolySumDef_10 p b f * g + f * mvpolyPolySumDef_10 p b g :=
    fun f g => (h_step_24345 p a b 0 f g).2.2.1
  let aux_sym_7888 : aux_sym_1448 p →+ aux_sym_1448 p := AddMonoidHom.mk' (mvpolyPolySumDef_10 p b) (fun f g => (h_step_24345 p a b 0 f g).2.2.2)
  have h_step_23429 : ∀ x : aux_sym_7579 p, mvpolyPolySumDef_10 p b (Polynomial.C x) = Polynomial.C (pderiv 0 x) := by
    intro x
    simp [mvpolyPolySumDef_10, Polynomial.sum_C_index, Polynomial.monomial_zero_left]
  have hN1 : mvpolyPolySumDef_10 p b 1 = 0 := by simpa using h_step_23429 1
  have h_step_36387 : ∀ j : ℕ, mvpolyPolySumDef_10 p b (om ^ (j + 1)) = ((j : aux_sym_1448 p) + 1) * om ^ j * mvpolyPolySumDef_10 p b om := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hL, ih]
      push_cast
      ring
  set c0 : ℕ → aux_sym_7579 p := fun j => if j ≤ n then c j else 0 with h_step_17458
  have aux_sym_7077 : c0 (n + 1) = 0 := by simp [h_step_17458]
  have hc0 : ∀ j, h ^ (r - p * j) ∣ c0 j := by
    intro j
    by_cases hj : j ≤ n
    · simp only [h_step_17458, hj, if_true]; exact hc j
    · simp only [h_step_17458, hj, if_false]; exact dvd_zero _
  have h_step_17208 : Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
    rw [hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [h_step_17458, this, if_true]
  have h_step_22641 : mvpolyPolySumDef_10 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.C (pderiv 0 (c0 j)) * om ^ j +
        Polynomial.C (c0 (j + 1)) * ((j : aux_sym_1448 p) + 1) * om ^ j * mvpolyPolySumDef_10 p b om) := by
    change aux_sym_7888 _ = _
    rw [map_sum]
    simp only [aux_sym_7888, AddMonoidHom.mk'_apply, hL, h_step_23429]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hN1, aux_sym_7077]
    simp only [mul_zero, add_zero, map_zero, zero_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_36387]; ring
  refine ⟨s * s, w + w, n, fun j => s * pderiv 0 (c0 j) - pderiv 0 s * c0 j +
    s * (((j : aux_sym_7579 p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)), hs.mul hs, h_step_45126.mul_left h_step_45126, ?_, ?_⟩
  · intro j
    refine dvd_add (dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left
      (dvd_trans (pow_dvd_pow h (by omega)) (hc0 j)) _)) ?_
    · by_cases hm : r - p * j = 0
      · rw [show r - 1 - p * j = 0 by omega, pow_zero]; exact one_dvd _
      · apply mvpoly_lem_289
        rw [show r - 1 - p * j + 1 = r - p * j by omega]
        exact hc0 j
    · have hd : h ^ (r - 1 - p * j) ∣ c0 (j + 1) * h ^ (p - 1) := by
        refine dvd_trans ?_ (mul_dvd_mul_right (hc0 (j + 1)) _)
        rw [← pow_add]
        apply pow_dvd_pow
        rw [mul_add, mul_one]
        generalize p * j = q
        omega
      have e : s * (((j : aux_sym_7579 p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)) =
          (s * ((j : aux_sym_7579 p) + 1) * g) * (c0 (j + 1) * h ^ (p - 1)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hd _
  · calc Polynomial.C (s * s) * mvpolyPolySumDef_10 p b Q
        = Polynomial.C s * mvpolyPolySumDef_10 p b (Polynomial.C s * Q) -
            Polynomial.C (pderiv 0 s) * (Polynomial.C s * Q) := by
          rw [hL, h_step_23429, map_mul]; ring
      _ = Polynomial.C s * mvpolyPolySumDef_10 p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) -
            Polynomial.C (pderiv 0 s) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
          rw [h_step_17208]
      _ = _ := by
          rw [h_step_22641, hom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one]
          ring

end aux_sym_5167.AuxNs191.aux_sym_9507
