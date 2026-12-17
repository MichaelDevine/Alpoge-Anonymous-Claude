module
public import Proofs.NumberField.NumberFieldPolyFinrank25
public import Proofs.Polynomial.Poly9

@[expose] public section

namespace AuxNs3019.AuxNs1893

open Polynomial

private theorem aux_lem_32423 (n : ℤ) : primeDef_135 (n ^ 2) := fun _ hp hdvd =>
  pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd) 2

private theorem aux_lt_lem_1007 (x : ℕ → ℤ) (M : ℕ)
    (hx : ∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) :
    ∀ i < M, x i ^ 2 = (i : ℤ) ^ 2 + (x 1 ^ 2 - x 0 ^ 2 - 1) * i + x 0 ^ 2
  | 0, _ => by ring
  | 1, _ => by push_cast; ring
  | i + 2, hi => by
    have h₀ := aux_lt_lem_1007 x M hx i (by omega)
    have h₁ := aux_lt_lem_1007 x M hx (i + 1) (by omega)
    push_cast at h₀ h₁ ⊢
    linear_combination hx i hi + 2 * h₁ - h₀

private theorem aux_lem_24651 {G : ℕ → ℕ} (hG : polyEvalDef_13 G) :
    AuxNs5176 G := by
  intro r hr f hfm hfd aux_sym_6822 aux_sym_5406
  refine hG r f 1 hfm.isPrimitive (hfd ▸ hr) hfd.le
    ((aux_lem_15020 f hfm).mp aux_sym_6822) one_ne_zero (one_dvd _) fun i hi => ?_
  exact Or.inr fun p hp aux_sym_6094 _ => aux_sym_5406 i hi p hp aux_sym_6094

private theorem aux_lem_24947 {G : ℕ → ℕ} (hG : AuxNs5176 G) :
    AuxNs2490 (G 2) := by
  intro M hM x hx
  have hsq := aux_lt_lem_1007 x M hx
  generalize x 1 ^ 2 - x 0 ^ 2 - 1 = a at hsq
  generalize x 0 ^ 2 = b at hsq
  have aux_sym_8921 : (X ^ 2 + C a * X + C b : ℤ[X]).degree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + C a * X + C b : ℤ[X]).Monic := by monicity!
  have hdisc : (X ^ 2 + C a * X + C b : ℤ[X]).discr = 0 := by
    by_contra h
    refine hG 2 one_le_two _ hmonic (natDegree_eq_of_degree_eq_some aux_sym_8921)
      ((aux_lem_15020 _ hmonic).2 h) fun i hi => ?_
    have := hsq i (by omega)
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [show (i : ℤ) ^ 2 + a * i + b = x i ^ 2 by linear_combination -this]
    exact aux_lem_32423 _
  rw [discr_of_degree_eq_two aux_sym_8921] at hdisc
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hdisc
  norm_num at hdisc
  obtain ⟨c, rfl⟩ : Even a :=
    (Int.even_pow' two_ne_zero).mp ⟨2 * b, by linear_combination hdisc⟩
  have hb : b = c ^ 2 :=
    mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by linear_combination -hdisc)
  exact ⟨c, fun i hi => by rw [hsq i hi, hb]; ring⟩

theorem aux_lem_24324 : auxDef_4395 := fun _ hG =>
  have hP := aux_lem_24651 hG
  ⟨hP, aux_lem_24947 hP⟩

end AuxNs3019.AuxNs1893
