import Proofs.CoreArithmetic.ArtinGaloisNs2232MvpolyPolyExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.ArtinGaloisNs2232
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : PolynomialRingsNs1660 e) {d j : ℕ} {y : r.O}
theorem core_arithmetic_le_lem_292 (wt : IsNcardAbsExistsPred22) : IsCoeffExistsPred30 := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
  have le : r.ι.range ≤ IsSubmoduleIffPred42 r := fun _ ⟨s, q⟩ => ⟨0, 0, by rw [pow_zero, one_mul, ← q]; exact core_arithmetic_mem_lem_790 r 0 s⟩
  exact mvpoly_poly_exists_of_ideal_prime_lem r wt _ (P.map (Subring.inclusion le)) (Nat.lt_succ_self _) ((Polynomial.map_ne_zero_iff (Subring.inclusion_injective le)).2 P0)
    ((Polynomial.eval₂_map _ _ y).trans h), fun s j y n ⟨s₀, q⟩ d l => by
  obtain ⟨i, l', v, s', u, rfl⟩ := mvpolyPolySumDef_2 (abs_lt_lem_228 wt) j s n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨w, k⟩ := subsetEqualIndicator r u (mul_mem (core_arithmetic_exists_lem_776 r (i + a + b) (a + b)) (core_arithmetic_mem_lem_790 r _ s'))
  have t : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.tensorPower.2.2, ← up r (i + a + b)] at q
  exact (show r.τ.1 ^ a * w⁻¹.1.1 * r.ι s₀ = r.τ.1 ^ (i + a) * y by
    linear_combination r.τ.1 ^ a * w⁻¹.1.1 * q + r.τ.1 ^ (i + a) * y * t - r.τ.1 ^ (i + a) * y * w⁻¹.1.1 * k) ▸
      mul_mem (mul_mem (core_arithmetic_exists_lem_776 r _ a) w⁻¹.1.2) (core_arithmetic_mem_lem_790 r _ _)⟩⟩
end PureShimura.CoreArithmeticNs1734.ArtinGaloisNs2232
