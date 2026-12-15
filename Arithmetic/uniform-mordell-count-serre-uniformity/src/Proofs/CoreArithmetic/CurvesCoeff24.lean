module

public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CoreArithmeticNs1392

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [CharZero L] [Algebra k L]

def coeffDef_24 (D : Derivation k K K) (x : K →ₐ[k] L) (f : K) : PowerSeries L :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • x (D^[n] f)

variable (D : Derivation k K K) (x : K →ₐ[k] L)

theorem coeff_eq_lem_720 (f : K) (n : ℕ) :
    PowerSeries.coeff n (coeffDef_24 D x f) = ((n.factorial : ℚ)⁻¹) • x (D^[n] f) := by
  simp [coeffDef_24]

theorem deriv_prop_lem_38 (f : K) :
    PowerSeries.derivative (R := L) (coeffDef_24 D x f) = coeffDef_24 D x (D f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_eq_lem_720, coeff_eq_lem_720, Function.iterate_succ_apply]
  have h : ((n + 1).factorial : L) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [Rat.smul_def, Nat.factorial_succ, Nat.cast_mul, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast]
  push_cast
  field_simp

theorem core_arithmetic_eq_lem_4804 (f g : K) : coeffDef_24 D x (f + g) = coeffDef_24 D x f + coeffDef_24 D x g := by
  ext n
  simp [coeff_eq_lem_720, iterate_map_add, smul_add]

theorem coeff_abs_ne_zero_lem_2 (f g : K) : coeffDef_24 D x (f * g) = coeffDef_24 D x f * coeffDef_24 D x g := by
  ext n
  induction n generalizing f g with
  | zero => rw [PowerSeries.coeff_mul]; simp [coeff_eq_lem_720]
  | succ n ih =>
    have hn : ((n : L) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, deriv_prop_lem_38,
      Derivation.leibniz D f g, smul_eq_mul, smul_eq_mul, core_arithmetic_eq_lem_4804, map_add, ih, ih,
      (PowerSeries.derivative (R := L)).leibniz, deriv_prop_lem_38, deriv_prop_lem_38, smul_eq_mul,
      smul_eq_mul, map_add]

theorem core_arithmetic_eq_lem_13264 (c : k) :
    coeffDef_24 D x (algebraMap k K c) = PowerSeries.C (algebraMap k L c) := by
  ext n
  rcases n with _ | n
  · simp [coeff_eq_lem_720]
  · rw [coeff_eq_lem_720, Function.iterate_succ_apply, Derivation.map_algebraMap, iterate_map_zero, map_zero,
      smul_zero, PowerSeries.coeff_C]
    simp

def coreArithmeticDef_2206 : K →ₐ[k] PowerSeries L where
  toFun := coeffDef_24 D x
  map_one' := by simpa using core_arithmetic_eq_lem_13264 D x 1
  map_mul' := coeff_abs_ne_zero_lem_2 D x
  map_zero' := by simpa using core_arithmetic_eq_lem_13264 D x 0
  map_add' := core_arithmetic_eq_lem_4804 D x
  commutes' c := by
    rw [core_arithmetic_eq_lem_13264]
    simp only [MvPowerSeries.algebraMap_apply]
    rfl

theorem core_arithmetic_eq_lem_13328 (f : K) : coreArithmeticDef_2206 D x f = coeffDef_24 D x f := rfl

theorem core_arithmetic_eq_lem_4870 {t : K} (ht : D t = 1) :
    coreArithmeticDef_2206 D x t = PowerSeries.C (x t) + PowerSeries.X := by
  ext n
  rw [core_arithmetic_eq_lem_13328, coeff_eq_lem_720, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [ht]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht, Derivation.map_one_eq_zero, iterate_map_zero]
    simp

end CoreArithmeticNs1392
end Corollaries.Curves
