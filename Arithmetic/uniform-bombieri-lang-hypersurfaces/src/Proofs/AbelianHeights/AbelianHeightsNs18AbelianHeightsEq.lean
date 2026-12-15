import Proofs.CoreArithmetic.Arithmetic2Prime
import Proofs.WittSubspace.CorollariesInfPlaceProd
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight

namespace Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs18

open AbcStatement NumberField Module IntermediateField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem abelian_heights_eq_lem_1872 (x : F) : AbelianHeightsNs446.affineHeight x = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h := Corollaries.witt_subspace_eq_lem_1570 (L := F) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, AbelianHeightsNs446.affineHeight, absLogHeight₁, absMulHeight₁, dite_eq_left hx, Real.log_rpow (Height.mulHeight₁_pos _), ht,
    Height.logHeight₁_eq_log_mulHeight₁, div_eq_inv_mul]

theorem prime_spectrum_log_lt_lem (x : F) : AbelianHeightsNs446.finrankLogDef_8 F x = logarithmicRadical x := by
  unfold AbelianHeightsNs446.finrankLogDef_8 AbelianHeightsNs446.primeSpectrumIdealNormIdealDef_8 logarithmicRadical
  rw [Real.log_finprod fun v => ?_]
  · congr 1
    refine finsum_congr fun v => ?_
    rw [finsum_eq_if, Valuation.map_sub_swap]
    split_ifs <;> simp
  · split_ifs
    · exact Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    · exact one_pos

def IsAbelianHeightsLePred94 (D : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ D)

theorem finrank_ne_zero_lem_8 (D : ℕ) : 2 ≤ IsAbelianHeightsLePred94 D := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2

theorem finrank_le_lem_96 {D : ℕ} (hF : finrank ℚ F ≤ D) (t : F) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    AbelianHeightsNs446.affineHeight t ≤ IsAbelianHeightsLePred94 D * (finrank ℚ F : ℝ) ^ 1 * (1 + AbelianHeightsNs446.finrankLogDef_8 F t + AbelianHeightsNs446.discrFinrankLogDef F) := by
  have h : ArtinGaloisNs1958 (finrank ℚ F) (1 / (((0 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) : ℕ) :=
    Arithmetic2.core_arithmetic_eq_lem_6320 _ 0
  have hle : 2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) ≤ IsAbelianHeightsLePred94 D := by
    have := Nat.pow_le_pow_right two_pos hF
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have H := (h F rfl t h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by linarith)))
  have hA : (2 : ℝ) ≤ IsAbelianHeightsLePred94 D := by exact_mod_cast finrank_ne_zero_lem_8 D
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hN : 0 ≤ logarithmicRadical t := div_nonneg
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hrd : (finrank ℚ F : ℝ) * AbelianHeightsNs446.discrFinrankLogDef F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  rw [abelian_heights_eq_lem_1872, prime_spectrum_log_lt_lem, pow_one, mul_assoc, mul_add, hrd]
  rw [show (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 by norm_num] at H
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 1 + logarithmicRadical t))
    (by linarith : (0 : ℝ) ≤ IsAbelianHeightsLePred94 D)
  have h4 := mul_le_mul_of_nonneg_right hA hN
  linarith

end Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs18
