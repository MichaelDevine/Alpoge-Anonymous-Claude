import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmeticNs2444

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

def sumDef_462 (u : Plane k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : CoreArithmeticNs30 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def subst (φ f : A) : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f

theorem poly_sum_eq_lem_2 (u : Plane k d) (T : ℂ) : (sumDef_462 u).map (evalRingHom T) = u.F T := by
  simp only [sumDef_462, Plane.F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C]

private theorem sum_eq_lem_2430 (u : Plane k d) : sumDef_462 u =
    X ^ k + (-C (X ^ (k + 1) : ℂ[X]) + ∑ p : CoreArithmeticNs30 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
  rw [sumDef_462, sub_eq_add_neg, add_assoc]

private theorem deg_sum_lt_lem_2 (hk : 0 < k) (u : Plane k d) : (-C (X ^ (k + 1) : ℂ[X]) +
    ∑ p : CoreArithmeticNs30 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) : ℂ[X][X]).degree < k := by
  rw [← mem_degreeLT]
  refine add_mem (neg_mem ?_) (sum_mem fun p _ => ?_) <;> rw [mem_degreeLT]
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

theorem nat_deg_lt_lem_4 (hk : 0 < k) (u : Plane k d) : (sumDef_462 u).Monic := by
  rw [sum_eq_lem_2430]
  exact monic_X_pow_add (deg_sum_lt_lem_2 hk u)

theorem deg_nat_deg_lt_lem_4 (hk : 0 < k) (u : Plane k d) : (sumDef_462 u).natDegree = k := by
  rw [sum_eq_lem_2430, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact deg_sum_lt_lem_2 hk u

theorem nat_deg_lt_lem_42 (hk : 0 < k) (u : Plane k d) (T : ℂ) : (u.F T).Monic := by
  rw [← poly_sum_eq_lem_2]
  exact (nat_deg_lt_lem_4 hk u).map _

theorem nat_deg_eq_lem_136 (hk : 0 < k) (u : Plane k d) (T : ℂ) : (u.F T).natDegree = k := by
  rw [← poly_sum_eq_lem_2, (nat_deg_lt_lem_4 hk u).natDegree_map, deg_nat_deg_lt_lem_4 hk]

theorem core_arithmetic_eq_lem_10744 (u : Plane k d) (φ f : A) : subst φ f (sumDef_462 u) = coeff_tot_deg_le_of_abs_lem u.1 φ f := by
  simp only [subst, sumDef_462, coeff_tot_deg_le_of_abs_lem, map_add, map_sub, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C,
    RingHom.coe_coe, aeval_X, aeval_C, Algebra.smul_def, mul_assoc]

theorem core_arithmetic_eq_lem_13754 (x : A →ₐ[ℂ] ℂ) (φ f : A) (P : ℂ[X][X]) :
    x (subst φ f P) = (P.map (evalRingHom (x φ))).eval (x f) := by
  rw [subst, coe_eval₂RingHom, eval_map]
  refine (hom_eval₂ P _ (x : A →+* ℂ) f).trans ?_
  congr 1
  exact RingHom.ext fun q => core_arithmetic_eq_lem_20908 x φ q

theorem core_arithmetic_iff_lem_428 (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (hu : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0)
    (P : ℂ[X][X]) : subst φ f P = 0 ↔ sumDef_462 u ∣ P := by
  have hm := nat_deg_lt_lem_4 hk u
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, core_arithmetic_eq_lem_10744, hu, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set r := P %ₘ sumDef_462 u with hr
  have IsPolyCoeffNatDegLePred6 : r.natDegree < k := by
    have := natDegree_modByMonic_lt P hm fun e => by
      have := deg_nat_deg_lt_lem_4 hk u
      rw [e, natDegree_one] at this
      omega
    rwa [deg_nat_deg_lt_lem_4 hk] at this
  have h0 : subst φ f r = 0 := by
    rw [← modByMonic_add_div P (sumDef_462 u), map_add, map_mul, core_arithmetic_eq_lem_10744, hu, zero_mul, add_zero] at h
    exact h
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range' _ IsPolyCoeffNatDegLePred6, Finset.sum_range] at h0
  have h1 := (core_arithmetic_eq_lem_19584 hf).polynomial_rings_eq_zero_lem_8 (q := fun j : Fin k => r.coeff j) hφ (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, RingHom.coe_coe, mvpoly_poly_exists_lem_72,
      Subalgebra.coe_zero] using congrArg Subtype.val h0)
  ext1 j
  by_cases hj : j < k
  · exact congrFun h1 ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
