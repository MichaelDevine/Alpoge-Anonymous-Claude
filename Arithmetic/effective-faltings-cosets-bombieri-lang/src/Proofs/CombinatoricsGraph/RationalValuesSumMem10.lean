module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

namespace Arithmetic2.Deduction.RationalValues

namespace WittSubspaceNs48

open Finset

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem sum_mem_lem_10 (a b : K) (n : ℕ) :
    D^[n] (a * b) = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, (n.choose mvpolyPolyAbsDef_78.1 : K) * (D^[mvpolyPolyAbsDef_78.1] a * D^[mvpolyPolyAbsDef_78.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] a * D^[j] b), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (n.choose mvpolyPolyAbsDef_78.2 : K) = n.choose mvpolyPolyAbsDef_78.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem combinatorics_graph_eq_zero_lem (n : ℕ) : D^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero D) n

noncomputable def core_arithmetic_eq_lem_24118 : K →+* PowerSeries K where
  toFun z := PowerSeries.mk fun n => D^[n] z / n.factorial
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [combinatorics_graph_eq_zero_lem]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, sum_mem_lem_10, sum_div]
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    have h := Nat.add_choose_mul_factorial_mul_factorial mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2
    rw [← Nat.choose_symm_add, hij] at h
    have hc : (n.choose mvpolyPolyAbsDef_78.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h' : (n.factorial : K) = n.choose mvpolyPolyAbsDef_78.1 * mvpolyPolyAbsDef_78.1.factorial * mvpolyPolyAbsDef_78.2.factorial := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    ext n
    simp [add_div]

end WittSubspaceNs48

theorem deriv_sum_eq_of_mvpoly_poly_lem_4 : WittSubspaceNs48 := fun _ _ _ D =>
  ⟨WittSubspaceNs48.core_arithmetic_eq_lem_24118 D, fun _ _ => by simp [WittSubspaceNs48.core_arithmetic_eq_lem_24118]⟩

end Arithmetic2.Deduction.RationalValues
