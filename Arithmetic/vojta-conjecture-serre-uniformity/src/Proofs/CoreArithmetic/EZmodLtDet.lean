module

public import Proofs.MatrixLinear.EMatrixLinearLt

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

theorem CoreArithmeticNs3226.zmod_lt_of_det_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      combinatoricsGraphDef_58 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, h_step_hyp_28838, diff_on_diff_exists_lem_8⟩ := H.sum_lt_of_det_zmod_lem
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).ArtinGaloisNs846 t := by
    refine hψ.left ?_
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one]; exact one_ne_zero
  obtain ⟨Y₁, h_eq_hyp_166⟩ := diff_on_diff_exists_lem_8 ψ hψ τ₂
  obtain ⟨Y₂, h_eq_hyp_428⟩ := diff_on_diff_exists_lem_8 _ diff_det_eq_of_matrix_lem_6 (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(h_eq_hyp_428 τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (h_eq_hyp_166 τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [h_step_hyp_28838 ψ hψ g]

end AbelianHeightsNs304.E
