module
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly7
public import Proofs.Prime.CoprimeLe
public import Proofs.Finset.FinsetProdLe
public import Proofs.Weierstrass.WeierstrassEq
public import Proofs.Prime.PrimeFinsetFinsuppEq

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private theorem aux_lem_21691 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAtInternal ε K) : weierstrassDef_56 ε K :=
  aux_sym_10130 ε K hε hε' hK aux_sym_1092
    (aux_lem_9874 ε K hε hε' hK (aux_lem_25427 ε K h))

private theorem complex_eq_of_weierstrass_lem (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp only [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem complex_le_of_weierstrass_lem_4 {ε K : ℝ} (hG : weierstrassDef_56 ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (aux_sym_2099 : IsGloballyMinimalInternal W) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) ≤
      6 ^ 12 * (K * (36 * (aux_sym_5228 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  refine le_trans ?_ (hG W hΔ aux_sym_2099)
  rw [complex_eq_of_weierstrass_lem]
  push_cast
  exact le_max_left _ _

private theorem aux_lem_4843 {ε X : ℝ} (hε' : ε < 1 / 5) (hX : 0 ≤ X) :
    ((6 : ℝ) ^ 12 * X ^ (6 / (1 - 5 * ε))) ^ (1 / 12 : ℝ) =
      6 * X ^ (1 / (2 * (1 - 5 * ε))) := by
  have aux_sym_8036 : (1 - 5 * ε) ≠ 0 := by linarith
  rw [mul_rpow (by positivity) (rpow_nonneg hX _), ← rpow_mul hX, ← rpow_natCast,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

theorem aux_lem_22809 : weierstrassComplexDef_35 := by
  intro ε K hε hε' hK aux_sym_1276 W hΔ aux_sym_2099
  have hS := complex_le_of_weierstrass_lem_4 (aux_lem_21691 hε hε' hK aux_sym_1276) W hΔ aux_sym_2099
  have hX : 0 ≤ K * (36 * (aux_sym_5228 W : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ auxDef_564 (W.map (Int.castRingHom ℂ)) := by
    rw [complex_eq_of_weierstrass_lem]
    positivity
  calc auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ)
      ≤ (6 ^ 12 * (K * (36 * (aux_sym_5228 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) ^
          (1 / 12 : ℝ) := rpow_le_rpow hS0 hS (by norm_num)
    _ = aux_sym_7981 ε K (aux_sym_5228 W) := by
      rw [aux_lem_4843 hε' hX, aux_sym_7981]

end AuxNs3019
