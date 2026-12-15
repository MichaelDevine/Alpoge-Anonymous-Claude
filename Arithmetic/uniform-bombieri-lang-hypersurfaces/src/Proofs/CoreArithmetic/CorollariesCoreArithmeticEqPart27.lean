module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs868

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem core_arithmetic_eq_lem_640 (σ : ℂ ≃+* ℂ) (p a : ℕ) (w : ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (IsSumEqZeroPred28 p a w) = IsSumEqZeroPred28 p a (σ w) := by
  ext N
  simp only [PowerSeries.coeff_map, IsSumEqZeroPred28, PowerSeries.coeff_mk, map_add, map_sub, map_sum,
    map_mul, map_natCast, apply_ite (σ : ℂ →+* ℂ), map_pow, map_inv₀, map_div₀, map_one, map_ofNat,
    map_zero, RingHom.coe_coe]

end Corollaries
