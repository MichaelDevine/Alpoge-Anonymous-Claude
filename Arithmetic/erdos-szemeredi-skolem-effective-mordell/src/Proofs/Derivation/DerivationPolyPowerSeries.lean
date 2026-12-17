module

public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace DerivationPolyNs

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [CharZero L] [Algebra k L]

def aux_sym_2409 (D : Derivation k K K) (x : K →ₐ[k] L) (f : K) : PowerSeries L :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • x (D^[n] f)

variable (D : Derivation k K K) (x : K →ₐ[k] L)

theorem coeff_eq_lem_140 (f : K) (n : ℕ) :
    PowerSeries.coeff n (aux_sym_2409 D x f) = ((n.factorial : ℚ)⁻¹) • x (D^[n] f) := by
  simp [aux_sym_2409]

theorem aux_eq_lem_10114 (f : K) :
    PowerSeries.derivative (R := L) (aux_sym_2409 D x f) = aux_sym_2409 D x (D f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_eq_lem_140, coeff_eq_lem_140, Function.iterate_succ_apply]
  have h : ((n + 1).factorial : L) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [Rat.smul_def, Nat.factorial_succ, Nat.cast_mul, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast]
  push_cast
  field_simp

theorem aux_eq_lem_3241 (f g : K) : aux_sym_2409 D x (f + g) = aux_sym_2409 D x f + aux_sym_2409 D x g := by
  ext n
  simp [coeff_eq_lem_140, iterate_map_add, smul_add]

theorem aux_lem_16942 (f g : K) : aux_sym_2409 D x (f * g) = aux_sym_2409 D x f * aux_sym_2409 D x g := by
  ext n
  induction n generalizing f g with
  | zero => rw [PowerSeries.coeff_mul]; simp [coeff_eq_lem_140]
  | succ n ih =>
    have hn : ((n : L) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, aux_eq_lem_10114,
      Derivation.leibniz D f g, smul_eq_mul, smul_eq_mul, aux_eq_lem_3241, map_add, ih, ih,
      (PowerSeries.derivative (R := L)).leibniz, aux_eq_lem_10114, aux_eq_lem_10114, smul_eq_mul,
      smul_eq_mul, map_add]

theorem power_series_alg_hom_eq_lem_2 (c : k) :
    aux_sym_2409 D x (algebraMap k K c) = PowerSeries.C (algebraMap k L c) := by
  ext n
  rcases n with _ | n
  · simp [coeff_eq_lem_140]
  · rw [coeff_eq_lem_140, Function.iterate_succ_apply, Derivation.map_algebraMap, iterate_map_zero, map_zero,
      smul_zero, PowerSeries.coeff_C]
    simp

def powerSeriesDef_23 : K →ₐ[k] PowerSeries L where
  toFun := aux_sym_2409 D x
  map_one' := by simpa using power_series_alg_hom_eq_lem_2 D x 1
  map_mul' := aux_lem_16942 D x
  map_zero' := by simpa using power_series_alg_hom_eq_lem_2 D x 0
  map_add' := aux_eq_lem_3241 D x
  commutes' c := by
    rw [power_series_alg_hom_eq_lem_2]
    simp only [MvPowerSeries.algebraMap_apply]
    rfl

theorem aux_eq_lem_8549 (f : K) : powerSeriesDef_23 D x f = aux_sym_2409 D x f := rfl

theorem power_series_eq_lem_4 {t : K} (ht : D t = 1) :
    powerSeriesDef_23 D x t = PowerSeries.C (x t) + PowerSeries.X := by
  ext n
  rw [aux_eq_lem_8549, coeff_eq_lem_140, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [ht]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht, Derivation.map_one_eq_zero, iterate_map_zero]
    simp

end DerivationPolyNs
end AuxNs3019.AuxNs6255
