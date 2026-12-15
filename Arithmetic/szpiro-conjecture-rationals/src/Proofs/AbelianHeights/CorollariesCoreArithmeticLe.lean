module
public import Proofs.AbelianHeights.CorollariesSizeRoot
public import Proofs.CoreArithmetic.CorollariesAbsLe672
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMem

@[expose] public section

namespace Corollaries

open AbcStatement Real

private theorem core_arithmetic_le_lem_4486 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAt ε K) : IsAbsNeZeroPred52 ε K :=
  core_arithmetic_eq_lem_23686 ε K hε hε' hK abelian_heights_eq_lem_238
    (core_arithmetic_ne_zero_lem_244 ε K hε hε' hK (core_arithmetic_lt_lem_694 ε K h))

private theorem abs_eq_lem_198 (W : WeierstrassCurve ℤ) :
    normDef (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp only [normDef, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem abelian_heights_le_lem_1132 {ε K : ℝ} (hG : IsAbsNeZeroPred52 ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (artin_galois_exists_of_submodule_matrix_lem : IsGloballyMinimal W) :
    normDef (W.map (Int.castRingHom ℂ)) ≤
      6 ^ 12 * (K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  refine le_trans ?_ (hG W hΔ artin_galois_exists_of_submodule_matrix_lem)
  rw [abs_eq_lem_198]
  push_cast
  exact le_max_left _ _

private theorem abelian_heights_eq_lem_456 {ε X : ℝ} (hε' : ε < 1 / 5) (hX : 0 ≤ X) :
    ((6 : ℝ) ^ 12 * X ^ (6 / (1 - 5 * ε))) ^ (1 / 12 : ℝ) =
      6 * X ^ (1 / (2 * (1 - 5 * ε))) := by
  have coeff_ne_zero_of_val_lem : (1 - 5 * ε) ≠ 0 := by linarith
  rw [mul_rpow (by positivity) (rpow_nonneg hX _), ← rpow_mul hX, ← rpow_natCast,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

theorem abelian_heights_eq_lem_2194 : IsAbelianHeightsNeZeroPred92 := by
  intro ε K hε hε' hK log_height_abs_le_lem W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hS := abelian_heights_le_lem_1132 (core_arithmetic_le_lem_4486 hε hε' hK log_height_abs_le_lem) W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hX : 0 ≤ K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ normDef (W.map (Int.castRingHom ℂ)) := by
    rw [abs_eq_lem_198]
    positivity
  calc normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ)
      ≤ (6 ^ 12 * (K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) ^
          (1 / 12 : ℝ) := rpow_le_rpow hS0 hS (by norm_num)
    _ = sizeRoot ε K (abelianHeightsDef_422 W) := by
      rw [abelian_heights_eq_lem_456 hε' hX, sizeRoot]

end Corollaries
