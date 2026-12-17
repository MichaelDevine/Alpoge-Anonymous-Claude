module
public import Proofs.PowerSeries.PowerSeriesZmodComplex

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem power_series_ring_hom_eq_lem (σ : ℂ ≃+* ℂ) (p a : ℕ) (w : ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (powerSeriesComplexFinsetDef p a w) = powerSeriesComplexFinsetDef p a (σ w) := by
  ext N
  simp only [PowerSeries.coeff_map, powerSeriesComplexFinsetDef, PowerSeries.coeff_mk, map_add, map_sub, map_sum,
    map_mul, map_natCast, apply_ite (σ : ℂ →+* ℂ), map_pow, map_inv₀, map_div₀, map_one, map_ofNat,
    map_zero, RingHom.coe_coe]

end AuxNs3019
