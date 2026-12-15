import Proofs.WittSubspace.MatrixLinearNs1664ProdEqNat
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

namespace CoreArithmeticNs1978

variable {K : Type} [Field K]

theorem deg_nat_deg_le_lem (n : ℕ) (u : K) : ((C ((n : K) ^ n) + C u * X) ^ n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have h : ((C ((n : K) ^ n) + C u * X) ^ n).natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have : (C ((n : K) ^ n) + C u * X).natDegree ≤ 1 := by
      rw [add_comm]
      exact natDegree_linear_le
    simpa using Nat.mul_le_mul_left n this
  exact (degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast n.lt_succ_self)

theorem deriv_eq_zero_lem_58 (n : ℕ) (u x : K) : (mvpolyPolyAbsDef n u).eval x = x ^ (n + 1) + ((n : K) ^ n + u * x) ^ n := by
  simp [mvpolyPolyAbsDef]

theorem deriv_eq_lem_264 {n : ℕ} (hn : 0 < n) (u x : K) (hx : (mvpolyPolyAbsDef n u).eval x = 0) :
    ((n : K) ^ n + u * x) * (derivative (mvpolyPolyAbsDef n u)).eval x = x ^ n * ((n + 1) * (n : K) ^ n + u * x) := by
  rw [deriv_eq_zero_lem_58] at hx
  have hd : (derivative (mvpolyPolyAbsDef n u)).eval x = (n + 1) * x ^ n + n * ((n : K) ^ n + u * x) ^ (n - 1) * u := by
    simp [mvpolyPolyAbsDef, derivative_pow]
  have hp : ((n : K) ^ n + u * x) * ((n : K) ^ n + u * x) ^ (n - 1) = ((n : K) ^ n + u * x) ^ n :=
    mul_pow_sub_one hn.ne' _
  rw [hd]
  linear_combination (n : K) * u * hp + (n : K) * u * hx

variable {n : ℕ} {u : K} {α : Fin (n + 1) → K}

theorem prod_eq_lem_248 (h : mvpolyPolyAbsDef n u = ∏ i, (X - C (α i))) (c : K) :
    ∏ i, (c + u * α i) = c ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - c) ^ n := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have he := deriv_eq_zero_lem_58 n u (-c / u)
  have h₁ : u * (-c / u) = -c := by field_simp
  have h₂ : ∀ i, c + u * α i = -u * (-c / u - α i) := fun i => by linear_combination h₁
  have h₃ : c ^ (n + 1) = (-u) ^ (n + 1) * (-c / u) ^ (n + 1) := by rw [← mul_pow, neg_mul, h₁, neg_neg]
  rw [h, eval_prod, h₁, ← sub_eq_add_neg] at he
  simp only [eval_sub, eval_X, eval_C] at he
  simp only [h₂]
  rw [Finset.prod_mul_distrib, he, h₃]
  simp [mul_add]

theorem prod_eq_lem_48 (h : mvpolyPolyAbsDef n u = ∏ i, (X - C (α i))) : (∏ i, α i) ^ 2 = (((n : K) ^ n) ^ n) ^ 2 := by
  have he := deriv_eq_zero_lem_58 n u 0
  rw [h, eval_prod] at he
  simp only [eval_sub, eval_X, eval_C, zero_sub, mul_zero, add_zero, zero_pow n.succ_ne_zero, zero_add] at he
  rw [← he, ← Finset.prod_pow, ← Finset.prod_pow]
  simp

theorem prod_mem_lem_318 [CharZero K] (hn : 0 < n) (h : mvpolyPolyAbsDef n u = ∏ i, (X - C (α i))) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
  have ha : ((n : K) ^ n) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne'))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, (mvpolyPolyAbsDef n u).eval (α i) = 0 := fun i => by
    rw [h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have key : ∏ i, (((n : K) ^ n + u * α i) * ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ i, (α i ^ n * ((n + 1) * (n : K) ^ n + u * α i)) := Finset.prod_congr rfl fun i _ => by
    rw [← deriv_eq_lem_264 hn u _ (witt_subspace_prop_of_mvpoly_poly_lem_138 i), h, CoreArithmeticNs1772.deriv_prod_mem_lem_10]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_eq_lem_248 h, prod_eq_lem_248 h, Finset.prod_pow,
    CoreArithmeticNs1772.matrix_linear_ne_zero_lem_610, sub_self, zero_pow hn.ne', mul_zero, add_zero] at key
  have hs : ((n + 1) * (n : K) ^ n) ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - (n + 1) * (n : K) ^ n) ^ n =
      ((n : K) ^ n) ^ (n + 1) * ((n + 1) ^ (n + 1) - u ^ (n + 1)) := by
    have h₁ : (n : K) ^ n - (n + 1) * (n : K) ^ n = -(n * (n : K) ^ n) := by ring
    rw [h₁, pow_succ (-u), mul_right_comm, ← mul_pow, neg_mul_neg, mul_pow, mul_pow, mul_pow]
    ring
  rw [hs, mul_left_comm ((∏ i, α i) ^ n)] at key
  have key₂ := congrArg (· ^ 2) (mul_left_cancel₀ ha key)
  simp only [mul_pow] at key₂
  rw [← pow_mul (-1 : K), mul_comm _ 2, pow_mul (-1 : K), neg_one_sq, one_pow, one_mul, ← pow_mul (∏ i, α i),
    mul_comm n 2, pow_mul (∏ i, α i), prod_eq_lem_48 h] at key₂
  rw [key₂]
  ring

end CoreArithmeticNs1978

theorem core_arithmetic_eq_lem_15448 : IsWittSubspaceEqPred1376 := by
  intro hD n F _ _ u hn
  have hm : (mvpolyPolyAbsDef n u).Monic := monic_X_pow_add (CoreArithmeticNs1978.deg_nat_deg_le_lem n u)
  have hd : (mvpolyPolyAbsDef n u).natDegree = n + 1 := by
    rw [mvpolyPolyAbsDef, natDegree_add_eq_left_of_degree_lt (by simpa using CoreArithmeticNs1978.deg_nat_deg_le_lem n u), natDegree_X_pow]
  let E := (mvpolyPolyAbsDef n u).SplittingField
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨α, hα⟩ := prod_eq_of_nat_deg_lem_4 (hm.map (algebraMap F E)) (SplittingField.splits (mvpolyPolyAbsDef n u))
    (by rw [hm.natDegree_map, hd])
  have hdisc := (hD F E (mvpolyPolyAbsDef n u) (n + 1) α hm.ne_zero (witt_subspace_prop_of_prod_lem_4 hm hα)).2
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
  rw [artin_galois_eq_lem_2092] at hα
  have hsq : (mvpolyPolyAbsDef n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
    apply (algebraMap F E).injective
    rw [map_pow, hdisc, CoreArithmeticNs1978.prod_mem_lem_318 hn hα]
    simp
  refine ⟨hm, hd, hsq, fun hu => ⟨E, inferInstance, inferInstance, inferInstance, α, ?_, hα⟩⟩
  have coeff_ne_zero_of_val_lem : algebraMap F E (mvpolyPolyAbsDef n u).discr ≠ 0 := by
    rw [_root_.map_ne_zero, ← sq_eq_zero_iff.ne, hsq]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')) (sub_ne_zero.2 hu))
  rw [hdisc] at coeff_ne_zero_of_val_lem
  refine Function.Injective.of_lt_imp_ne fun i j hij he => coeff_ne_zero_of_val_lem ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 hij) (by simp [he]))

end Arithmetic2.MilnorWood.MatrixLinearNs1664
