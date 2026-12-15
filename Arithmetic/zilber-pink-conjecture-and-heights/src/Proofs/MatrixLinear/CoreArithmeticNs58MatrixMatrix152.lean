module
public import Proofs.AbelianHeights.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex

variable {g M : ℕ}

def matrixMatrixDef_152 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (σ : ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℂ) (Fin.lastCases (motive := fun _ => ℂ) σ w j)
    (fun i' => Fin.lastCases (motive := fun _ => ℂ) (w i') (fun j' => τ i' j') j) i

def matrixLinearDef_1260 (c : CoreArithmeticNs3768 g M) (e e' : Fin M) : CoreArithmeticNs3768 (g + 1) M :=
  (Fin.lastCases (motive := fun _ => Fin M) e c.1, Fin.lastCases (motive := fun _ => Fin M) e' c.2)

theorem matrix_linear_prop_of_matrix_lem_82 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (w : Fin g → ℂ) :
    ∀ᶠ t : ℝ in Filter.atTop, Siegel (matrixMatrixDef_152 τ w (t * I)) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map im with h_step_hyp_54166
  set v : Fin g → ℝ := fun i => (w i).im
  have hY : Y.PosDef := hτ.2
  have h_tendsto_hyp_104 : Yᵀ = Y := by rw [h_step_hyp_54166, ← transpose_map, hτ.1.eq]
  set u : Fin g → ℝ := Y⁻¹ *ᵥ v with h_step_hyp_42056
  have h_mem_hyp_1758 : Y *ᵥ u = v := by
    rw [h_step_hyp_42056, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Y).mp hY.isUnit), one_mulVec]
  filter_upwards [Filter.eventually_gt_atTop (v ⬝ᵥ u)] with t ht
  have hsymm : (matrixMatrixDef_152 τ w (t * I)).IsSymm := by
    refine IsSymm.ext fun i j => ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [matrixMatrixDef_152, hτ.1.apply]
  refine ⟨hsymm, posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩⟩
  · refine IsHermitian.ext fun i j => ?_
    simpa using congrArg Complex.im (hsymm.apply i j)
  set x' : Fin g → ℝ := fun i => x (Fin.castSucc i)
  set a : ℝ := x (Fin.last g)
  have matrix_linear_eq_lem_5150 : star x ⬝ᵥ ((matrixMatrixDef_152 τ w (t * I)).map im *ᵥ x) =
      x' ⬝ᵥ (Y *ᵥ x') + a * (x' ⬝ᵥ v) + a * (v ⬝ᵥ x') + t * a ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_castSucc, matrixMatrixDef_152, Y, v, x', a, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    have hc : ∀ i, x (Fin.last g) * (x i.castSucc * (w i).im) = x i.castSucc * ((w i).im * x (Fin.last g)) :=
      fun i => by ring
    simp only [hc]
    ring
  have h_le_hyp_5066 : u ⬝ᵥ (Y *ᵥ x') = v ⬝ᵥ x' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h_tendsto_hyp_104, h_mem_hyp_1758]
  have hsq : (x' + a • u) ⬝ᵥ (Y *ᵥ (x' + a • u)) =
      x' ⬝ᵥ (Y *ᵥ x') + a * (x' ⬝ᵥ v) + a * (v ⬝ᵥ x') + a ^ 2 * (v ⬝ᵥ u) := by
    rw [mulVec_add, mulVec_smul, h_mem_hyp_1758, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, h_le_hyp_5066, dotProduct_comm u v]
    simp only [smul_eq_mul]
    ring
  have hnn : 0 ≤ (x' + a • u) ⬝ᵥ (Y *ᵥ (x' + a • u)) := by
    simpa using hY.posSemidef.dotProduct_mulVec_nonneg (x' + a • u)
  rw [matrix_linear_eq_lem_5150]
  by_cases h0 : a = 0
  · have h_log_height_le_hyp_4 : x' ≠ 0 := by
      intro h
      apply hx
      funext i
      induction i using Fin.lastCases with
      | last => exact h0
      | cast i => exact congrFun h i
    have hpos := hY.dotProduct_mulVec_pos h_log_height_le_hyp_4
    simp only [star_trivial] at hpos
    simpa [h0] using hpos
  · have hpos : 0 < (t - v ⬝ᵥ u) * a ^ 2 := mul_pos (sub_pos.mpr ht) (by positivity)
    nlinarith [hsq, hnn, hpos]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
