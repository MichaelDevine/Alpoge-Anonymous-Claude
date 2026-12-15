import Proofs.PolynomialRings.DConvexMeasureNs1494

noncomputable section
namespace Arithmetic2.D
open Polynomial

variable {K : Type} [Field K]

def IsCoeffLePred4 (a : ℕ) : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X ^ a)

theorem coeff_le_lem_78 (a : ℕ) (u : K[X][X]) (m i : ℕ) :
    ((IsCoeffLePred4 a u).coeff m).coeff i =
      if a * i ≤ m then (u.coeff i).coeff (m - a * i) else 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i' c =>
    have h : IsCoeffLePred4 a (monomial i' c) = (c.map C * C (X ^ i')) * X ^ (a * i') := by
      rw [IsCoeffLePred4, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, mul_pow, ← C_pow, ← pow_mul]
      ring
    rw [h, coeff_mul_X_pow', coeff_monomial]
    by_cases hi : i = i'
    · subst hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all
    · have hi' : i' ≠ i := Ne.symm hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all

theorem nat_deg_le_lem_212 {a n : ℕ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a (n : ℤ) u) :
    (IsCoeffLePred4 a u).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  ext i
  rw [coeff_le_lem_78, coeff_zero]
  split_ifs with h
  · by_cases hc : u.coeff i = 0
    · simp [hc]
    · apply coeff_eq_zero_of_natDegree_lt
      have h' : (u.coeff i).natDegree + a * i ≤ n := by exact_mod_cast hu i hc
      generalize a * i = w at h h'
      omega
  · rfl

theorem coeff_nat_deg_ne_zero_lem_4 {a i : ℕ} {u : K[X][X]} (hc : u.coeff i ≠ 0) :
    (u.coeff i).natDegree + a * i ≤ (IsCoeffLePred4 a u).natDegree ∧ IsCoeffLePred4 a u ≠ 0 := by
  have h1 : ((IsCoeffLePred4 a u).coeff ((u.coeff i).natDegree + a * i)).coeff i ≠ 0 := by
    rw [coeff_le_lem_78]
    split_ifs with h
    · rw [Nat.add_sub_cancel]
      exact leadingCoeff_ne_zero.mpr hc
    · exact absurd (Nat.le_add_left _ _) h
  have h2 : (IsCoeffLePred4 a u).coeff ((u.coeff i).natDegree + a * i) ≠ 0 := fun h => h1 (by rw [h, coeff_zero])
  exact ⟨le_natDegree_of_ne_zero h2, fun h => h2 (by rw [h, coeff_zero])⟩

theorem core_arithmetic_eq_lem_5576 : NatDegStruct38 := by
  intro K _ a N G G₁ G₂ hG h₁ h₂ hN hw
  have mvpoly_poly_ideal_exists_lem_42 := nat_deg_le_lem_212 hw
  have IsPolyCoeffNatDegLePred6 : N = G₁.natDegree + G₂.natDegree := by rw [← hN, hG, h₁.natDegree_mul h₂]
  have l₁ := coeff_nat_deg_ne_zero_lem_4 (a := a) (i := G₁.natDegree) (u := G₁)
    (by rw [h₁.coeff_natDegree]; exact one_ne_zero)
  have l₂ := coeff_nat_deg_ne_zero_lem_4 (a := a) (i := G₂.natDegree) (u := G₂)
    (by rw [h₂.coeff_natDegree]; exact one_ne_zero)
  have hmul : (IsCoeffLePred4 a G).natDegree =
      (IsCoeffLePred4 a G₁).natDegree + (IsCoeffLePred4 a G₂).natDegree := by
    rw [hG, map_mul, natDegree_mul l₁.2 l₂.2]
  have b₁ := l₁.1
  have b₂ := l₂.1
  simp only [h₁.coeff_natDegree, h₂.coeff_natDegree, natDegree_one, zero_add] at b₁ b₂
  rw [IsPolyCoeffNatDegLePred6, mul_add] at mvpoly_poly_ideal_exists_lem_42
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := (coeff_nat_deg_ne_zero_lem_4 (a := a) hi).1
    have key : (G₁.coeff i).natDegree + a * i ≤ a * G₁.natDegree := by linarith
    exact_mod_cast key
  · have := (coeff_nat_deg_ne_zero_lem_4 (a := a) hi).1
    have key : (G₂.coeff i).natDegree + a * i ≤ a * G₂.natDegree := by linarith
    exact_mod_cast key

end Arithmetic2.D
