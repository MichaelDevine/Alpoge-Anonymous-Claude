module
public import Proofs.CoreArithmetic.CurveReductionDerivEq402

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k : Type} [Field k]

private theorem coeff_eq_lem_322 {R : Type} [CommRing R] (u : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap u).coeff i).coeff j = (u.coeff j).coeff i := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem coeff_nat_deg_iff_lem_2 (u : k[X][Y]) (m : ℕ) :
    (Bivariate.swap u).natDegree ≤ m ↔ ∀ j, (u.coeff j).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← coeff_eq_lem_322, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [coeff_eq_lem_322, h j i hi, coeff_zero]

private theorem card_ne_zero_lem_16 {u : k[X][Y]} (hu : u ≠ 0) : Bivariate.swap u ≠ 0 := by
  rwa [Ne, AddEquivClass.map_eq_zero_iff]

private theorem coeff_nat_deg_le_lem_20 {n : ℕ} {G A B : k[X][Y]} (h : G = A * B) (hG : G ≠ 0)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (j : ℕ) : (A.coeff j).natDegree ≤ n := by
  have hA : A ≠ 0 := by rintro rfl; exact hG (by rw [h, zero_mul])
  have hB : B ≠ 0 := by rintro rfl; exact hG (by rw [h, mul_zero])
  rw [← coeff_nat_deg_iff_lem_2] at hX
  revert j
  rw [← coeff_nat_deg_iff_lem_2]
  rw [h, map_mul, natDegree_mul (card_ne_zero_lem_16 hA) (card_ne_zero_lem_16 hB)] at hX
  omega

private theorem deriv_coeff_nat_deg_le_lem_10 {m : ℕ} {A : k[X][Y]} (h : ∀ j, (A.coeff j).natDegree ≤ m)
    (j : ℕ) : ((derivative A).coeff j).natDegree ≤ m := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((j : k[X]) + 1).natDegree = 0 := by exact_mod_cast natDegree_natCast (R := k) (j + 1)
  rw [this, add_zero]
  exact h _

private theorem nat_deg_le_lem_252 {G A : k[X][Y]} (hm : G.Monic) (hA : A ∣ G) (hu : ¬IsUnit A) :
    1 ≤ A.natDegree := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hu
  have hl := hm.isUnit_leadingCoeff_of_dvd hA
  rw [leadingCoeff, h0] at hl
  rw [eq_C_of_natDegree_eq_zero h0]
  exact hl.map C

theorem irred_prop_of_deriv_coeff_lem {n : ℕ} {G : k[X][Y]} (hm : G.Monic) (hn : G.natDegree = n) (core_arithmetic_le_lem_1142 : 0 < n)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (hchar : ∀ i : ℕ, 0 < i → i ≤ n → (i : k) ≠ 0)
    (det_exists_lem_30 : ∀ u : k[X][Y], u.natDegree + 2 ≤ n → (∀ j, (u.coeff j).natDegree ≤ n) →
      G ∣ polynomial_rings_eq_lem_1032 G (derivative G) u → u = 0) : Irreducible G := by
  have h_ne_zero_hyp_1506 : G ≠ 0 := hm.ne_zero
  have h_det_hyp_70 : ¬IsUnit G := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  by_contra hirr
  obtain ⟨A, h_irred_hyp_38, B, hAB⟩ := WfDvdMonoid.exists_irreducible_factor h_det_hyp_70 h_ne_zero_hyp_1506
  have h_ne_zero_hyp_1368 : A ≠ 0 := h_irred_hyp_38.ne_zero
  have hB0 : B ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_1506 (by rw [hAB, mul_zero])
  have hn1 : 1 ≤ A.natDegree := nat_deg_le_lem_252 hm ⟨B, hAB⟩ h_irred_hyp_38.not_isUnit
  have IsPolyCoeffNatDegLePred6 : n = A.natDegree + B.natDegree := by rw [← hn, hAB, natDegree_mul h_ne_zero_hyp_1368 hB0]
  by_cases log_height_le_lem_26 : A ∣ B
  ·
    obtain ⟨Q, rfl⟩ := log_height_le_lem_26
    have h_ne_zero_hyp_604 : Q ≠ 0 := by rintro rfl; exact hB0 (mul_zero A)
    have h_step_hyp_19510 : Q.natDegree + 2 ≤ n := by rw [natDegree_mul h_ne_zero_hyp_1368 h_ne_zero_hyp_604] at IsPolyCoeffNatDegLePred6; omega
    have h_le_hyp_3318 := coeff_nat_deg_le_lem_20 (show G = Q * (A * A) by rw [hAB]; ring) h_ne_zero_hyp_1506 hX
    refine h_ne_zero_hyp_604 (det_exists_lem_30 Q h_step_hyp_19510 h_le_hyp_3318 ⟨A ^ 2 * (polynomial_rings_eq_lem_2266 Q * derivative (derivative Q) -
        derivative Q * polynomial_rings_eq_lem_2266 (derivative Q)) + A * Q * (2 * polynomial_rings_eq_lem_2266 A * derivative (derivative Q) -
        2 * derivative A * polynomial_rings_eq_lem_2266 (derivative Q) - 2 * polynomial_rings_eq_lem_2266 (derivative A) * derivative Q +
        2 * derivative (derivative A) * polynomial_rings_eq_lem_2266 Q) + A * (-4 * polynomial_rings_eq_lem_2266 A * derivative Q ^ 2 +
        4 * derivative A * polynomial_rings_eq_lem_2266 Q * derivative Q) + Q ^ 2 * (4 * polynomial_rings_eq_lem_2266 A * derivative (derivative A) -
        4 * derivative A * polynomial_rings_eq_lem_2266 (derivative A)) + Q * (-2 * polynomial_rings_eq_lem_2266 A * derivative A * derivative Q +
        2 * derivative A ^ 2 * polynomial_rings_eq_lem_2266 Q), ?_⟩)
    rw [hAB]
    simp only [polynomial_rings_eq_lem_1032, polynomial_rings_eq_lem_660, derivative_mul, derivative_add, deriv_eq_lem_802, core_arithmetic_eq_lem_16618]
    ring
  ·
    have h_ne_zero_hyp_2002 : ¬IsUnit B := fun h => hirr (hAB ▸ (irreducible_mul_isUnit h).mpr h_irred_hyp_38)
    have hn2 : 1 ≤ B.natDegree := nat_deg_le_lem_252 hm ⟨A, by rw [hAB, mul_comm]⟩ h_ne_zero_hyp_2002
    set n1 := A.natDegree with h_step_hyp_58516
    set polynomial_rings_not_lem_24 := B.natDegree with h_step_hyp_2282
    obtain ⟨m, hmn⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set u0 : k[X][Y] := C (polynomial_rings_not_lem_24 : k[X]) * (derivative A * B) - C (n1 : k[X]) * (A * derivative B) with hu0
    have h_step_hyp_61688 : (derivative A).coeff (n1 - 1) = A.leadingCoeff * (n1 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn1, ← Nat.cast_add_one, Nat.sub_add_cancel hn1]
      rfl
    have h_eq_hyp_5226 : (derivative B).coeff (polynomial_rings_not_lem_24 - 1) = B.leadingCoeff * (polynomial_rings_not_lem_24 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn2, ← Nat.cast_add_one, Nat.sub_add_cancel hn2]
      rfl
    have h_sum_le_hyp_20 := natDegree_derivative_le A
    have h_step_hyp_38314 := natDegree_derivative_le B
    have hdu : (derivative A * B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have h_step_hyp_42908 : (A * derivative B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have h_nat_deg_le_hyp : u0.natDegree + 2 ≤ n := by
      suffices u0.natDegree ≤ m by omega
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hu0, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · have hcu : (derivative A * B).coeff N = (derivative A).coeff (n1 - 1) * B.coeff polynomial_rings_not_lem_24 := by
          rw [show N = n1 - 1 + polynomial_rings_not_lem_24 by omega]
          exact coeff_mul_add_eq_of_natDegree_le h_sum_le_hyp_20 le_rfl
        have h_exp_le_hyp_16 : (A * derivative B).coeff N = A.coeff n1 * (derivative B).coeff (polynomial_rings_not_lem_24 - 1) := by
          rw [show N = n1 + (polynomial_rings_not_lem_24 - 1) by omega]
          exact coeff_mul_add_eq_of_natDegree_le le_rfl h_step_hyp_38314
        rw [hcu, h_exp_le_hyp_16, h_step_hyp_61688, h_eq_hyp_5226]
        simp only [leadingCoeff]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (hdu.trans_lt h), coeff_eq_zero_of_natDegree_lt (h_step_hyp_42908.trans_lt h)]
        ring
    have h_det_hyp_82 : ∀ j, (u0.coeff j).natDegree ≤ n := by
      rw [← coeff_nat_deg_iff_lem_2]
      have h_le_hyp_6126 := (coeff_nat_deg_iff_lem_2 G n).mpr hX
      rw [hAB, map_mul, natDegree_mul (card_ne_zero_lem_16 h_ne_zero_hyp_1368) (card_ne_zero_lem_16 hB0)] at h_le_hyp_6126
      have hsA := (coeff_nat_deg_iff_lem_2 _ _).mpr
        (deriv_coeff_nat_deg_le_lem_10 ((coeff_nat_deg_iff_lem_2 A _).mp le_rfl))
      have hsB := (coeff_nat_deg_iff_lem_2 _ _).mpr
        (deriv_coeff_nat_deg_le_lem_10 ((coeff_nat_deg_iff_lem_2 B _).mp le_rfl))
      have key : ∀ (c : ℕ) (p q : k[X][Y]), (Bivariate.swap (C (c : k[X]) * (p * q))).natDegree ≤
          (Bivariate.swap p).natDegree + (Bivariate.swap q).natDegree := by
        intro c p q
        rw [map_mul, map_mul, Bivariate.swap_C, Polynomial.map_natCast]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, zero_add]
        exact natDegree_mul_le
      rw [hu0, map_sub]
      exact (natDegree_sub_le _ _).trans (max_le ((key _ _ _).trans (by omega)) ((key _ _ _).trans (by omega)))
    have hW : G ∣ polynomial_rings_eq_lem_1032 G (derivative G) u0 := by
      refine ⟨(C (n1 : k[X]) + C (polynomial_rings_not_lem_24 : k[X])) * (A * derivative A * polynomial_rings_eq_lem_2266 B * derivative (derivative B) -
        A * derivative A * derivative B * polynomial_rings_eq_lem_2266 (derivative B) +
        A * polynomial_rings_eq_lem_2266 (derivative A) * derivative B ^ 2 -
        A * derivative (derivative A) * polynomial_rings_eq_lem_2266 B * derivative B +
        polynomial_rings_eq_lem_2266 A * derivative A * B * derivative (derivative B) -
        2 * polynomial_rings_eq_lem_2266 A * derivative A * derivative B ^ 2 -
        polynomial_rings_eq_lem_2266 A * derivative (derivative A) * B * derivative B -
        derivative A ^ 2 * B * polynomial_rings_eq_lem_2266 (derivative B) + 2 * derivative A ^ 2 * polynomial_rings_eq_lem_2266 B * derivative B +
        derivative A * polynomial_rings_eq_lem_2266 (derivative A) * B * derivative B), ?_⟩
      rw [hu0, hAB]
      simp only [polynomial_rings_eq_lem_1032, polynomial_rings_eq_lem_660, derivative_mul, derivative_add, derivative_sub, derivative_C,
        deriv_eq_lem_802, core_arithmetic_eq_lem_16618, core_arithmetic_eq_lem_22768, deriv_coeff_eq_zero_lem_16, derivative_natCast, C_0]
      ring
    have h0 := det_exists_lem_30 u0 h_nat_deg_le_hyp h_det_hyp_82 hW
    rw [hu0, sub_eq_zero] at h0
    have hdvd : A ∣ C (polynomial_rings_not_lem_24 : k[X]) * (derivative A * B) := by
      rw [h0]
      exact ⟨C (n1 : k[X]) * derivative B, by ring⟩
    have hcast : ∀ i : ℕ, 0 < i → i ≤ n → (i : k[X]) ≠ 0 := fun i hi core_arithmetic_prop_lem_2620 => by
      rw [← map_natCast C i]
      exact C_ne_zero.mpr (hchar i hi core_arithmetic_prop_lem_2620)
    have hunit : IsUnit (C (polynomial_rings_not_lem_24 : k[X]) : k[X][Y]) := by
      rw [← map_natCast C polynomial_rings_not_lem_24]
      exact isUnit_C.mpr (isUnit_C.mpr (hchar polynomial_rings_not_lem_24 (by omega) (by omega)).isUnit)
    rcases h_irred_hyp_38.prime.dvd_or_dvd hdvd with h | h
    · exact h_irred_hyp_38.not_isUnit (isUnit_of_dvd_unit h hunit)
    rcases h_irred_hyp_38.prime.dvd_or_dvd h with h | h
    · have h_deriv_ne_zero_hyp_16 : derivative A ≠ 0 := by
        intro h'
        rw [h', coeff_zero] at h_step_hyp_61688
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr h_ne_zero_hyp_1368) (hcast n1 (by omega) (by omega)) h_step_hyp_61688.symm
      have h1 := natDegree_le_of_dvd h h_deriv_ne_zero_hyp_16
      have h2 := natDegree_derivative_lt (p := A) (by omega)
      omega
    · exact log_height_le_lem_26 h

end Arithmetic2.CurveReduction
