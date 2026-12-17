module
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace AuxNs3019

open PowerSeries

variable {A : Type*} [CommRing A]

noncomputable def powerSeriesDef_20 (u : (PowerSeries A)ˣ) : PowerSeries A :=
  X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)

theorem power_series_eq_lem_25 (u : (PowerSeries A)ˣ) :
    X * derivative (R := A) (u : PowerSeries A) = (u : PowerSeries A) * powerSeriesDef_20 u := by
  have h := u.mul_inv
  rw [powerSeriesDef_20]
  rw [mul_comm (u : PowerSeries A), mul_assoc, u.inv_mul, mul_one]

theorem eq_of_power_series_lem_2 (u v : (PowerSeries A)ˣ) : powerSeriesDef_20 (u * v) = powerSeriesDef_20 u + powerSeriesDef_20 v := by
  have hu := u.mul_inv
  have aux_sym_6589 := v.mul_inv
  simp only [powerSeriesDef_20, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    _ = X * derivative (R := A) (v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) +
        X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by ring
    _ = _ := by rw [hu, aux_sym_6589, mul_one, mul_one, add_comm]

private theorem power_series_eq_zero_lem_3 : powerSeriesDef_20 (1 : (PowerSeries A)ˣ) = 0 := by
  simp [powerSeriesDef_20]

private noncomputable def powerSeriesDef_18 : (PowerSeries A)ˣ →* Multiplicative (PowerSeries A) where
  toFun u := Multiplicative.ofAdd (powerSeriesDef_20 u)
  map_one' := by rw [power_series_eq_zero_lem_3, ofAdd_zero]
  map_mul' u v := by rw [eq_of_power_series_lem_2, ofAdd_add]

theorem eq_of_power_series_lem_22 (u : (PowerSeries A)ˣ) (e : ℤ) :
    powerSeriesDef_20 (u ^ e) = C (e : A) * powerSeriesDef_20 u := by
  have h := map_zpow (powerSeriesDef_18 (A := A)) u e
  change Multiplicative.ofAdd (powerSeriesDef_20 (u ^ e)) = Multiplicative.ofAdd (powerSeriesDef_20 u) ^ e at h
  rw [← ofAdd_zsmul] at h
  rw [Multiplicative.ofAdd.injective h, zsmul_eq_mul, map_intCast]

theorem sum_prod_eq_of_power_series_lem {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries A)ˣ) (e : ι → ℤ) :
    powerSeriesDef_20 (∏ i ∈ s, u i ^ e i) = ∑ i ∈ s, C (e i : A) * powerSeriesDef_20 (u i) := by
  have h := map_prod (powerSeriesDef_18 (A := A)) (fun i => u i ^ e i) s
  change Multiplicative.ofAdd (powerSeriesDef_20 (∏ i ∈ s, u i ^ e i)) =
    ∏ i ∈ s, Multiplicative.ofAdd (powerSeriesDef_20 (u i ^ e i)) at h
  rw [← ofAdd_sum] at h
  rw [Multiplicative.ofAdd.injective h]
  exact Finset.sum_congr rfl fun i _ => eq_of_power_series_lem_22 (u i) (e i)

end AuxNs3019
