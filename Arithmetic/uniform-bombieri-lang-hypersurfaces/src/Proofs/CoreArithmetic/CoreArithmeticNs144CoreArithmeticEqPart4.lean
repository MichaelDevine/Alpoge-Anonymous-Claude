import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

theorem core_arithmetic_eq_lem_7652 : IsCoreArithmeticEqPred798 := by
  intro h_step_hyp_14330 integral_le_lem_24 val_fld_3230 limit
  obtain ⟨c, hc⟩ := val_fld_3230
  refine ⟨c, ?_⟩
  intro n Y _ _ C a Δ φ f M hC hbase h_step_hyp_57654 hanti hf hM
  obtain ⟨B, h_step_hyp_11202, h_step_hyp_28008, hB⟩ := integral_le_lem_24 (n + 1) Δ
  have hloc : ∀ k, ∃ F, (C.core_arithmetic_prop_of_inj_lem (B k)).ComplexAnalyticNs154 F ∧
      (∀ x, C.p x ∈ B k → coeffAbsSumDef a (C.p x) = 0 → F x = f x) ∧
      ∫⁻ x in C.p ⁻¹' B k, wt F (φ k + 2 • C.α) x ∂C.μ ≤
        c * ENNReal.ofReal (1 + Hyperbolic.matrixNormSumDef a) * M := fun k =>
    hc n Y C a (B k) (φ k) f M hC (hB k).1 (hB k).2.1 (by rw [hbase]; exact (hB k).2.2)
      (h_step_hyp_57654 k) hf (hM k)
  choose F h_step_hyp_8560 h_norm_lt_hyp_86 h_mem_hyp_2390 using hloc
  have h_step_hyp_46676 := h_step_hyp_14330.germ (n + 1) Y C hC
  have h_cont_hyp_258 : Continuous C.α := by
    have hp : Continuous C.p := hC.cont
    refine Continuous.log (by unfold Hyperbolic.matrixNormSumDef; fun_prop) (fun x => ?_)
    have : 0 ≤ Hyperbolic.matrixNormSumDef (C.p x) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖C.p x i‖)
    linarith
  have hcont : ∀ k, ContinuousOn (φ k + 2 • C.α) C.matrix_linear_prop_of_mvpoly_poly_lem_2 := fun k =>
    ((h_step_hyp_46676.smooth ℝ (φ k) (h_step_hyp_57654 k).1).1).add (h_cont_hyp_258.const_smul 2).continuousOn
  have h_ne_hyp_8 : c * ENNReal.ofReal (1 + Hyperbolic.matrixNormSumDef a) * (M : ENNReal) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
  obtain ⟨G, ν, hν, hG, hlim, hint⟩ := limit (n + 1) Y C B (fun k => φ k + 2 • C.α) F
    (c * ENNReal.ofReal (1 + Hyperbolic.matrixNormSumDef a) * M) hC h_step_hyp_11202 (fun k => (hB k).1.1)
    (h_step_hyp_28008.trans hbase.symm) hcont (fun i j hij => add_le_add (hanti hij) le_rfl) h_ne_hyp_8
    (fun k => ⟨h_step_hyp_8560 k, h_mem_hyp_2390 k⟩)
  refine ⟨G, hG, ?_, hint⟩
  intro x hx h0
  have hx' : C.p x ∈ ⋃ k, B k := by rw [h_step_hyp_28008, ← hbase]; exact hx
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx'
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ j in Filter.atTop, f x = F (ν j) x := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with j hj
    exact (h_norm_lt_hyp_86 (ν j) x (h_step_hyp_11202 (hj.trans (hν.id_le j)) hk₀) h0).symm
  exact tendsto_nhds_unique (hlim x hx) (tendsto_const_nhds.congr' matrix_linear_eq_of_mvpoly_poly_lem_12)

end Arithmetic2.MilnorWood.CoreArithmeticNs144
