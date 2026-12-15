import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix194

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm NumberField Module
open AbcStatement (ht)

private theorem finrank_le_lem_40 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold finrankLogDef_14
  positivity

private theorem sum_le_lem_770 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ height_2 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height_2
  linarith

private theorem abelian_heights_le_lem_696 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ coreArithmeticDef_1626 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = coreArithmeticDef_1626 0 b := by simp only [coreArithmeticDef_1626]; ring

private theorem abelian_heights_le_lem_624 (hF : IsCoreArithmeticLePred296) (b : ℕ) : coreArithmeticDef_1626 0 b ≤ artinGaloisDef_40 0 2 b := by
  have h := ((hF 0).2.2 (coreArithmeticDef_1626 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem abelian_heights_le_lem_1066 (hF : IsCoreArithmeticLePred296) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ artinGaloisDef_40 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ coreArithmeticDef_1626 0 g := abelian_heights_le_lem_696 g
    _ ≤ artinGaloisDef_40 0 2 g := abelian_heights_le_lem_624 hF g

theorem abelian_heights_le_lem_480 : IsWittSubspaceEqPred864 := by
  intro hF F _ _ K W g γ _ c J hK hW matrix_eq_zero_lem_168
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (artinGaloisDef_40 0 2 g : ℝ) := by
    exact_mod_cast abelian_heights_le_lem_1066 hF hK hW
  have he := finrank_le_lem_40 F
  have hh := sum_le_lem_770 c
  have hL : (0 : ℝ) ≤ (artinGaloisDef_40 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * finrankLogDef_14 F
      ≤ (artinGaloisDef_40 0 2 g : ℝ) * finrankLogDef_14 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := matrix_eq_zero_lem_168

end Arithmetic2.FixedDegree
