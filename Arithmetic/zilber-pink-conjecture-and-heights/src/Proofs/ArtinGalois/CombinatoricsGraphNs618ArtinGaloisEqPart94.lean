module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart82
public import Proofs.CoreArithmetic.ArtinGaloisNs952CoreArithmeticExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_6710 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsDisjointExistsPred4 artinGaloisDef_1328 := by
  obtain ⟨C, hC⟩ := ArtinGaloisNs952.artin_galois_le_of_disjoint_lem_6 h
  refine ⟨C, fun artinGaloisDef_1328 prop_fld_2202 => ?_⟩
  intro S₀ R B κ δ J I' h_eq_hyp_2056 h_log_eq_hyp_4 matrix_eq_zero_lem_168 hB h_disjoint_hyp_20 hR hB0 hκ h_le_hyp_2576 hδ h_step_hyp_25952
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have h_le_hyp_13608 : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have h_step_hyp_30426 : ConvexMeasureNs1194 S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := h_log_eq_hyp_4
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨MatrixLinearNs1282, ⟨h_step_hyp_61868, h_step_hyp_17578, K, hK, hKI⟩, h_step_hyp_7478, h_step_hyp_178, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    ArtinGaloisNs952.core_arithmetic_exists_lem_380
      {u : h.W.M.F | h.ConvexMeasureReductionNs2 u ∧ ConvexMeasureNs1194 u δ (R + 1) ∧ ∃ K : Finset CombinatoricsGraphNs16, MatrixLinearNs370.ConvexMeasureConeNs26 K u ∧ Disjoint K I'}
      h.height_2 (fun u hu => h.sum_le_lem_770 hu.1) ⟨h_eq_hyp_2056, h_step_hyp_30426, J, matrix_eq_zero_lem_168, h_disjoint_hyp_20.symm⟩ hB hs
  refine ⟨MatrixLinearNs1282, h_step_hyp_61868, h_step_hyp_17578, ⟨K, hK, hKI⟩, ?_, h_step_hyp_7478, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist MatrixLinearNs1282 S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := MatrixLinearNs1282) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC MatrixLinearNs1282 R ((B + 3) / κ) δ K I' h_step_hyp_61868 h_step_hyp_17578 hK hKI hR h_le_hyp_13608 hδ (hinv ▸ h_step_hyp_25952)
      (fun u hu1 hu2 hu3 => artin_galois_exists_of_submodule_matrix_lem u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right prop_fld_2202 hl
    nlinarith

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
