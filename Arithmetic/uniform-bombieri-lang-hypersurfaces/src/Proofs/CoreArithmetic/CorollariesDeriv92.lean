module
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace Corollaries

open PowerSeries

variable {A : Type*} [CommRing A]

noncomputable def derivDef_92 (u : (PowerSeries A)ˣ) : PowerSeries A :=
  X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)

theorem deriv_prop_lem_52 (u : (PowerSeries A)ˣ) :
    X * derivative (R := A) (u : PowerSeries A) = (u : PowerSeries A) * derivDef_92 u := by
  have h := u.mul_inv
  rw [derivDef_92]
  rw [mul_comm (u : PowerSeries A), mul_assoc, u.inv_mul, mul_one]

theorem core_arithmetic_eq_lem_2414 (u v : (PowerSeries A)ˣ) : derivDef_92 (u * v) = derivDef_92 u + derivDef_92 v := by
  have hu := u.mul_inv
  have core_arithmetic_eq_lem_15176 := v.mul_inv
  simp only [derivDef_92, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    _ = X * derivative (R := A) (v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) +
        X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by ring
    _ = _ := by rw [hu, core_arithmetic_eq_lem_15176, mul_one, mul_one, add_comm]

private theorem core_arithmetic_eq_zero_lem_374 : derivDef_92 (1 : (PowerSeries A)ˣ) = 0 := by
  simp [derivDef_92]

private noncomputable def coreArithmeticDef_1918 : (PowerSeries A)ˣ →* Multiplicative (PowerSeries A) where
  toFun u := Multiplicative.ofAdd (derivDef_92 u)
  map_one' := by rw [core_arithmetic_eq_zero_lem_374, ofAdd_zero]
  map_mul' u v := by rw [core_arithmetic_eq_lem_2414, ofAdd_add]

theorem core_arithmetic_eq_lem_20664 (u : (PowerSeries A)ˣ) (e : ℤ) :
    derivDef_92 (u ^ e) = C (e : A) * derivDef_92 u := by
  have h := map_zpow (coreArithmeticDef_1918 (A := A)) u e
  change Multiplicative.ofAdd (derivDef_92 (u ^ e)) = Multiplicative.ofAdd (derivDef_92 u) ^ e at h
  rw [← ofAdd_zsmul] at h
  rw [Multiplicative.ofAdd.injective h, zsmul_eq_mul, map_intCast]

theorem sum_prod_mem_lem_182 {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries A)ˣ) (e : ι → ℤ) :
    derivDef_92 (∏ i ∈ s, u i ^ e i) = ∑ i ∈ s, C (e i : A) * derivDef_92 (u i) := by
  have h := map_prod (coreArithmeticDef_1918 (A := A)) (fun i => u i ^ e i) s
  change Multiplicative.ofAdd (derivDef_92 (∏ i ∈ s, u i ^ e i)) =
    ∏ i ∈ s, Multiplicative.ofAdd (derivDef_92 (u i ^ e i)) at h
  rw [← ofAdd_sum] at h
  rw [Multiplicative.ofAdd.injective h]
  exact Finset.sum_congr rfl fun i _ => core_arithmetic_eq_lem_20664 (u i) (e i)

end Corollaries
