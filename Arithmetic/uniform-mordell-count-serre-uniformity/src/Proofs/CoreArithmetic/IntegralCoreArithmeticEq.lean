module
public import Proofs.AbelianHeights.IntegralFinrankLe316
public import Proofs.WittSubspace.IntegralFinrankAbsEq
public import Proofs.AbelianHeights.IntegralLogHeightLe

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

theorem core_arithmetic_eq_lem_9930 : IsWittSubspaceExistsPred60 := by
  obtain ⟨C, hC, h⟩ := AbelianHeightsStruct106
  refine ⟨C, hC, fun F _ _ a b x y hy hΔ => ⟨finrank_le_lem_316 a b x, (h F a b x y hy hΔ).1,
    fun u hu => abelian_heights_eq_lem_138 hu a b x, (h F a b x y hy hΔ).2, fun E _ _ f => ?_⟩⟩
  have h := log_height_finrank_eq_lem_44 f ![x ^ 6, a ^ 3, b ^ 2]
  have hf : f ∘ ![x ^ 6, a ^ 3, b ^ 2] = ![f x ^ 6, f a ^ 3, f b ^ 2] := by
    ext i; fin_cases i <;> simp
  rw [hf] at h
  simp only [logHeightFinrankDef_6]
  rw [mul_comm (12 : ℝ), mul_comm (12 : ℝ), ← div_div, ← div_div, h]

end Corollaries.Integral
