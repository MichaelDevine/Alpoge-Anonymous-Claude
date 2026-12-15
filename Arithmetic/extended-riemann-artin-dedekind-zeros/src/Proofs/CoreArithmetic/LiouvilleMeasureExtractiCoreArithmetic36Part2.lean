module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs762BoundPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

open CoreArithmeticNs762 in
theorem core_arithmetic_prop_lem_36 (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)] (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}
    (hu : CombinatoricsGraphNs74 𝒰 u) {c₀ : C} (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).WittSubspaceSystemNs) {h s : ℝ} (hh : 0 < h) (hs : h < s)
    {matrixLinearDef_284 matrixLinearDef_666 : PolynomialRingsNs2058 C Unit} (MatrixLinearNs1188 : TensorLiouvilleNs54 F 𝒰 h u (fun _ σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) matrixLinearDef_284)
    (CoreArithmeticNs1650 : TensorLiouvilleNs54 F 𝒰 s u (fun _ σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) matrixLinearDef_666)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ matrixLinearDef_666.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((matrixLinearDef_284.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          matrixLinearDef_284.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 : 0 < s := hh.trans hs
  have hD := matrixLinearDef_284.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
    (Matrix.fromRows 1 0) (by rintro (i | i) j hq <;> simp_all [Matrix.one_apply])
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hD
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [Real.zero_rpow (sub_pos.2 ((div_lt_one hs0).2 hs)).ne']
  refine tendsto_le_lem (div_pos hh hs0) fun p hp => ?_
  have hp0 : 0 < p := (sub_nonneg.2 (NNReal.coe_le_coe.2 hD)).trans_lt hp
  refine core_arithmetic_le_of_log_exp_lem (h_step_hyp_9336 := matrixLinearDef_284.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0
    (Nat.cast_pos.2 Fintype.card_pos) hp0 fun n => ?_
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).sum_mem_of_ideal_lem_10) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i _ => hu (a i).c
  have hG := (hR.const_mul Real.pi).const_add s
  rw [mul_zero, add_zero] at hG
  have h_poly_hyp_20 := MatrixLinearNs1188 (fun _ : ρ => ⟨(), 0⟩) a v
  have WittSubspaceNs1172 := MatrixLinearNs1188 (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have ComplexAnalyticNs18 := CoreArithmeticNs1650 (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have e (x : ℝ) : s * (h / s * x) = h * x := by field_simp
  simp only [mul_zero, neg_zero, e] at h_poly_hyp_20 WittSubspaceNs1172 ComplexAnalyticNs18
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    ((tendsto_const_nhds.div hG hs0.ne').rexp)) (tendsto_eq_lem_582 hh hs0 _ p n hR hG ComplexAnalyticNs18 h_poly_hyp_20) ?_
  filter_upwards [hA, h₀, (WittSubspaceNs1172.sub h_poly_hyp_20).eventually (gt_mem_nhds hp)] with σ hA h₀ hY
  exact core_arithmetic_prop_of_matrix_lem_100 F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => TensorLiouvilleTellNs.norm_le_lem_1004 _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).sum_mem_of_ideal_lem_10) (fun i _ => TensorLiouvilleTellNs.norm_le_lem_1004 _)
      (mem_univ i))
    le_rfl hp0 rfl rfl (by rintro (i | i); exacts [TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _, h₀.2.up (mul_zero h).ge])
    (sub_lt_iff_lt_add'.1 hY).le n

end PlacedTensorLiouville.LiouvilleMeasureExtraction
