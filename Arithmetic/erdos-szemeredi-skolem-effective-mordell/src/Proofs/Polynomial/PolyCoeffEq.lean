module
public import Proofs.Derivation.DerivationPolyRingHomEq

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k : Type} [Field k]

private theorem coeff_eq_of_poly_lem_21 {R : Type} [CommRing R] (u : R[X][Y]) (i j : ℕ) :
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

private theorem poly_coeff_iff_lem_2 (u : k[X][Y]) (m : ℕ) :
    (Bivariate.swap u).natDegree ≤ m ↔ ∀ j, (u.coeff j).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← coeff_eq_of_poly_lem_21, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [coeff_eq_of_poly_lem_21, h j i hi, coeff_zero]

private theorem ne_zero_of_poly_lem_10 {u : k[X][Y]} (hu : u ≠ 0) : Bivariate.swap u ≠ 0 := by
  rwa [Ne, AddEquivClass.map_eq_zero_iff]

private theorem poly_coeff_le_lem_11 {n : ℕ} {G A B : k[X][Y]} (h : G = A * B) (hG : G ≠ 0)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (j : ℕ) : (A.coeff j).natDegree ≤ n := by
  have hA : A ≠ 0 := by rintro rfl; exact hG (by rw [h, zero_mul])
  have hB : B ≠ 0 := by rintro rfl; exact hG (by rw [h, mul_zero])
  rw [← poly_coeff_iff_lem_2] at hX
  revert j
  rw [← poly_coeff_iff_lem_2]
  rw [h, map_mul, natDegree_mul (ne_zero_of_poly_lem_10 hA) (ne_zero_of_poly_lem_10 hB)] at hX
  omega

private theorem poly_coeff_le_lem_71 {m : ℕ} {A : k[X][Y]} (h : ∀ j, (A.coeff j).natDegree ≤ m)
    (j : ℕ) : ((derivative A).coeff j).natDegree ≤ m := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((j : k[X]) + 1).natDegree = 0 := by exact_mod_cast natDegree_natCast (R := k) (j + 1)
  rw [this, add_zero]
  exact h _

private theorem poly_le_lem_171 {G A : k[X][Y]} (hm : G.Monic) (hA : A ∣ G) (hu : ¬IsUnit A) :
    1 ≤ A.natDegree := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hu
  have hl := hm.isUnit_leadingCoeff_of_dvd hA
  rw [leadingCoeff, h0] at hl
  rw [eq_C_of_natDegree_eq_zero h0]
  exact hl.map C

theorem of_poly_coeff_lem_28 {n : ℕ} {G : k[X][Y]} (hm : G.Monic) (hn : G.natDegree = n) (aux_sym_1930 : 0 < n)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (hchar : ∀ i : ℕ, 0 < i → i ≤ n → (i : k) ≠ 0)
    (aux_sym_5181 : ∀ u : k[X][Y], u.natDegree + 2 ≤ n → (∀ j, (u.coeff j).natDegree ≤ n) →
      G ∣ aux_decl_533 G (derivative G) u → u = 0) : Irreducible G := by
  have h_step_41509 : G ≠ 0 := hm.ne_zero
  have h_step_38913 : ¬IsUnit G := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  by_contra hirr
  obtain ⟨A, h_step_16082, B, hAB⟩ := WfDvdMonoid.exists_irreducible_factor h_step_38913 h_step_41509
  have h_step_37854 : A ≠ 0 := h_step_16082.ne_zero
  have hB0 : B ≠ 0 := by rintro rfl; exact h_step_41509 (by rw [hAB, mul_zero])
  have hn1 : 1 ≤ A.natDegree := poly_le_lem_171 hm ⟨B, hAB⟩ h_step_16082.not_isUnit
  have aux_sym_8921 : n = A.natDegree + B.natDegree := by rw [← hn, hAB, natDegree_mul h_step_37854 hB0]
  by_cases aux_sym_2075 : A ∣ B
  ·
    obtain ⟨Q, rfl⟩ := aux_sym_2075
    have h_step_17208 : Q ≠ 0 := by rintro rfl; exact hB0 (mul_zero A)
    have h_step_17269 : Q.natDegree + 2 ≤ n := by rw [natDegree_mul h_step_37854 h_step_17208] at aux_sym_8921; omega
    have h_step_12133 := poly_coeff_le_lem_11 (show G = Q * (A * A) by rw [hAB]; ring) h_step_41509 hX
    refine h_step_17208 (aux_sym_5181 Q h_step_17269 h_step_12133 ⟨A ^ 2 * (aux_decl_624 Q * derivative (derivative Q) -
        derivative Q * aux_decl_624 (derivative Q)) + A * Q * (2 * aux_decl_624 A * derivative (derivative Q) -
        2 * derivative A * aux_decl_624 (derivative Q) - 2 * aux_decl_624 (derivative A) * derivative Q +
        2 * derivative (derivative A) * aux_decl_624 Q) + A * (-4 * aux_decl_624 A * derivative Q ^ 2 +
        4 * derivative A * aux_decl_624 Q * derivative Q) + Q ^ 2 * (4 * aux_decl_624 A * derivative (derivative A) -
        4 * derivative A * aux_decl_624 (derivative A)) + Q * (-2 * aux_decl_624 A * derivative A * derivative Q +
        2 * derivative A ^ 2 * aux_decl_624 Q), ?_⟩)
    rw [hAB]
    simp only [aux_decl_533, aux_decl_499, derivative_mul, derivative_add, eq_of_poly_lem_275, eq_of_poly_lem_190]
    ring
  ·
    have h_step_53770 : ¬IsUnit B := fun h => hirr (hAB ▸ (irreducible_mul_isUnit h).mpr h_step_16082)
    have hn2 : 1 ≤ B.natDegree := poly_le_lem_171 hm ⟨A, by rw [hAB, mul_comm]⟩ h_step_53770
    set n1 := A.natDegree with h_step_51798
    set aux_sym_6544 := B.natDegree with h_step_1957
    obtain ⟨m, hmn⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set u0 : k[X][Y] := C (aux_sym_6544 : k[X]) * (derivative A * B) - C (n1 : k[X]) * (A * derivative B) with hu0
    have h_step_54585 : (derivative A).coeff (n1 - 1) = A.leadingCoeff * (n1 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn1, ← Nat.cast_add_one, Nat.sub_add_cancel hn1]
      rfl
    have h_step_30259 : (derivative B).coeff (aux_sym_6544 - 1) = B.leadingCoeff * (aux_sym_6544 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn2, ← Nat.cast_add_one, Nat.sub_add_cancel hn2]
      rfl
    have h_step_8017 := natDegree_derivative_le A
    have h_step_33835 := natDegree_derivative_le B
    have hdu : (derivative A * B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have h_step_37899 : (A * derivative B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have h_step_963 : u0.natDegree + 2 ≤ n := by
      suffices u0.natDegree ≤ m by omega
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hu0, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · have hcu : (derivative A * B).coeff N = (derivative A).coeff (n1 - 1) * B.coeff aux_sym_6544 := by
          rw [show N = n1 - 1 + aux_sym_6544 by omega]
          exact coeff_mul_add_eq_of_natDegree_le h_step_8017 le_rfl
        have h_step_8070 : (A * derivative B).coeff N = A.coeff n1 * (derivative B).coeff (aux_sym_6544 - 1) := by
          rw [show N = n1 + (aux_sym_6544 - 1) by omega]
          exact coeff_mul_add_eq_of_natDegree_le le_rfl h_step_33835
        rw [hcu, h_step_8070, h_step_54585, h_step_30259]
        simp only [leadingCoeff]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (hdu.trans_lt h), coeff_eq_zero_of_natDegree_lt (h_step_37899.trans_lt h)]
        ring
    have h_step_45997 : ∀ j, (u0.coeff j).natDegree ≤ n := by
      rw [← poly_coeff_iff_lem_2]
      have h_step_22058 := (poly_coeff_iff_lem_2 G n).mpr hX
      rw [hAB, map_mul, natDegree_mul (ne_zero_of_poly_lem_10 h_step_37854) (ne_zero_of_poly_lem_10 hB0)] at h_step_22058
      have hsA := (poly_coeff_iff_lem_2 _ _).mpr
        (poly_coeff_le_lem_71 ((poly_coeff_iff_lem_2 A _).mp le_rfl))
      have hsB := (poly_coeff_iff_lem_2 _ _).mpr
        (poly_coeff_le_lem_71 ((poly_coeff_iff_lem_2 B _).mp le_rfl))
      have key : ∀ (c : ℕ) (p q : k[X][Y]), (Bivariate.swap (C (c : k[X]) * (p * q))).natDegree ≤
          (Bivariate.swap p).natDegree + (Bivariate.swap q).natDegree := by
        intro c p q
        rw [map_mul, map_mul, Bivariate.swap_C, Polynomial.map_natCast]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, zero_add]
        exact natDegree_mul_le
      rw [hu0, map_sub]
      exact (natDegree_sub_le _ _).trans (max_le ((key _ _ _).trans (by omega)) ((key _ _ _).trans (by omega)))
    have hW : G ∣ aux_decl_533 G (derivative G) u0 := by
      refine ⟨(C (n1 : k[X]) + C (aux_sym_6544 : k[X])) * (A * derivative A * aux_decl_624 B * derivative (derivative B) -
        A * derivative A * derivative B * aux_decl_624 (derivative B) +
        A * aux_decl_624 (derivative A) * derivative B ^ 2 -
        A * derivative (derivative A) * aux_decl_624 B * derivative B +
        aux_decl_624 A * derivative A * B * derivative (derivative B) -
        2 * aux_decl_624 A * derivative A * derivative B ^ 2 -
        aux_decl_624 A * derivative (derivative A) * B * derivative B -
        derivative A ^ 2 * B * aux_decl_624 (derivative B) + 2 * derivative A ^ 2 * aux_decl_624 B * derivative B +
        derivative A * aux_decl_624 (derivative A) * B * derivative B), ?_⟩
      rw [hu0, hAB]
      simp only [aux_decl_533, aux_decl_499, derivative_mul, derivative_add, derivative_sub, derivative_C,
        eq_of_poly_lem_275, eq_of_poly_lem_190, eq_of_poly_lem_267, poly_eq_lem_127, derivative_natCast, C_0]
      ring
    have h0 := aux_sym_5181 u0 h_step_963 h_step_45997 hW
    rw [hu0, sub_eq_zero] at h0
    have hdvd : A ∣ C (aux_sym_6544 : k[X]) * (derivative A * B) := by
      rw [h0]
      exact ⟨C (n1 : k[X]) * derivative B, by ring⟩
    have hcast : ∀ i : ℕ, 0 < i → i ≤ n → (i : k[X]) ≠ 0 := fun i hi aux_sym_7472 => by
      rw [← map_natCast C i]
      exact C_ne_zero.mpr (hchar i hi aux_sym_7472)
    have hunit : IsUnit (C (aux_sym_6544 : k[X]) : k[X][Y]) := by
      rw [← map_natCast C aux_sym_6544]
      exact isUnit_C.mpr (isUnit_C.mpr (hchar aux_sym_6544 (by omega) (by omega)).isUnit)
    rcases h_step_16082.prime.dvd_or_dvd hdvd with h | h
    · exact h_step_16082.not_isUnit (isUnit_of_dvd_unit h hunit)
    rcases h_step_16082.prime.dvd_or_dvd h with h | h
    · have h_step_50139 : derivative A ≠ 0 := by
        intro h'
        rw [h', coeff_zero] at h_step_54585
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr h_step_37854) (hcast n1 (by omega) (by omega)) h_step_54585.symm
      have h1 := natDegree_le_of_dvd h h_step_50139
      have h2 := natDegree_derivative_lt (p := A) (by omega)
      omega
    · exact aux_sym_2075 h

end aux_sym_5167.aux_sym_3096
