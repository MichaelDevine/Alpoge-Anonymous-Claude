import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq
import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Genus LinearRecurrenceNs130

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {D : ℂ[X]}

private theorem core_arithmetic_ne_zero_lem_690 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : CoreArithmeticEchelonNs2 k y) :
    deriv_sum_eq_of_coeff_lem y ≠ 0 ∧ (deriv_sum_eq_of_coeff_lem y).order = -((k : ℤ) + 1) := by
  have hc : ∀ j : ℤ, (deriv_sum_eq_of_coeff_lem y).coeff j = (j + 1) • y.coeff (j + 1) := fun j => by
    simp [deriv_sum_eq_of_coeff_lem, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h1 : (deriv_sum_eq_of_coeff_lem y).coeff (-((k : ℤ) + 1)) ≠ 0 := by
    rw [hc, show -((k : ℤ) + 1) + 1 = -k by ring, hy.1]
    simpa using hk.ne'
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1,
    coeff_eq_lem_324 (fun j hj => by rw [hc, hy.2 _ (by omega), smul_zero]) h1⟩

private theorem poly_nat_deg_ne_zero_lem_4 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : CoreArithmeticEchelonNs2 k y) (hD : D ≠ 0) :
    aeval y D ≠ 0 ∧ (aeval y D).order = -((D.natDegree * k : ℕ) : ℤ) := by
  have core_arithmetic_eq_lem_15176 : ∀ i ∈ Finset.range (D.natDegree + 1), CoreArithmeticEchelonNs2 (i * k) (y ^ i) := fun i _ => hy.pow i
  have hlt : ∀ i ∈ Finset.range (D.natDegree + 1), D.natDegree * k < i * k → D.coeff i = 0 := fun i _ hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_mul_lt_mul_right hi k.zero_le)
  have h1 : (aeval y D).coeff (-((D.natDegree * k : ℕ) : ℤ)) ≠ 0 := by
    rw [coeff_sum_mem_of_nat_deg_lem_2 y D.natDegree.lt_succ_self, coeff_sum_mem_lem_14 (w := fun i => i * k)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk hij) core_arithmetic_eq_lem_15176 (Finset.self_mem_range_succ _) hlt]
    exact mt leadingCoeff_eq_zero.1 hD
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, coeff_eq_lem_324 ?_ h1⟩
  rw [coeff_sum_mem_of_nat_deg_lem_2 y D.natDegree.lt_succ_self]
  exact sum_mem_lem_1272 (w := fun i => i * k) core_arithmetic_eq_lem_15176 fun i hi h => hlt i hi (by exact_mod_cast h)

theorem MatrixLinearCommNs.polynomial_rings_eq_zero_lem_8 {ω : ℂ⸨X⸩} (h : MatrixLinearCommNs φ 0 D ω) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) : ω = 0 := by
  have h2 := h.2
  rw [mvpoly_poly_exists_lem_72, ZeroMemClass.coe_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (poly_nat_deg_ne_zero_lem_4 hk hφ h.1).1

theorem MatrixLinearCommNs.polynomial_rings_iff_lem_222 {ω : ℂ⸨X⸩} (h : MatrixLinearCommNs φ a D ω) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (ha : a ≠ 0) {n : ℕ}
    (hn : a.1.order = -n) : (∀ j < 0, ω.coeff j = 0) ↔ n + k < k * D.natDegree := by
  have h2 := h.2
  rw [mvpoly_poly_exists_lem_72] at h2
  obtain ⟨hd, hd'⟩ := core_arithmetic_ne_zero_lem_690 hk hφ
  obtain ⟨he, matrix_linear_eq_zero_lem_1192⟩ := poly_nat_deg_ne_zero_lem_4 hk hφ h.1
  have ha' : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
  have hω : ω ≠ 0 := fun e => mul_ne_zero ha' hd (by rw [h2, e, mul_zero])
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul ha' hd, HahnSeries.order_mul he hω, hn, hd', matrix_linear_eq_zero_lem_1192] at ho
  rw [← HahnSeries.le_order_iff_forall hω, mul_comm k]
  omega

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
