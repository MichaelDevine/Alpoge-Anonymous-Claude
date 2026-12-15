module

public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.WittSubspace.CorollariesWittSubspaceEq
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open AbcStatement

private theorem core_arithmetic_eq_lem_15540 {F : Type} [Field F] [CharZero F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ)
    (hφ : ∀ x, φ (τ x) = starRingEnd ℂ (φ x)) (x y : F) :
    ((dist (φ x) (φ y) : ℝ) : ℂ) ^ 2 = φ ((x - y) * τ (x - y)) := by
  rw [map_mul, hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_sub, dist_eq_norm]
  push_cast
  rfl

theorem core_arithmetic_eq_lem_19092 : IsAbelianHeightsEqPred702 := by
  intro log_height_finrank_le_lem_62 F _ _ τ φ hφ b x y hx hy ⟨t, hdist⟩
  refine ⟨t, (log_height_finrank_le_lem_62 F t (2 * b + 1)).2 ?_, hdist⟩
  have hsq : (t : F) ^ 2 = (x - y) * τ (x - y) := by
    apply φ.injective
    rw [← core_arithmetic_eq_lem_15540 τ φ hφ, hdist, map_pow, map_ratCast]
    push_cast
    rfl
  have deriv_coeff_nat_deg_le_lem_6 := Corollaries.finrank_ne_zero_lem_20 (t : F) 2
  have hmul := Corollaries.log_height_le_lem_132 (x - y) (τ (x - y))
  have hsub := Corollaries.abelian_heights_le_lem_870 x y
  rw [hsq, Nat.cast_ofNat] at deriv_coeff_nat_deg_le_lem_6
  rw [witt_subspace_eq_lem_2014 F τ] at hmul
  have diff_on_diff_exists_lem_8 := Real.log_two_lt_d9
  push_cast
  linarith

end Corollaries.AbelianHeightsNs156
