import Proofs.Measure.MeasureComplexFilterEq
import Proofs.Measure.MeasureMvpolyPolyEq3

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1}

omit [TopologicalSpace X] in
theorem complex_sum_ne_zero_lem_2 {r : ℕ} (W : Fin r → X → ℂ) {F : Set X} (hF : F.Finite)
    (hW : ∀ x ∈ F, 0 < aux_sym_273 W x) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ j, c j * W j x ≠ 0 := by
  have := hF.to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun (x : F) (j : Fin r) => W j x)
    fun x hx => (hW x x.2).ne' ((iff_of_complex_lem_47 _).2 hx)
  refine ⟨fun j => l fun i => if j = i then 1 else 0, fun x hx => ?_⟩
  have h := hl ⟨x, hx⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem norm_sum_le_lem_9 {r : ℕ} (c v : Fin r → ℂ) : ‖∑ j, c j * v j‖ ^ 2 ≤ aux_sym_1914 c * aux_sym_1914 v := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) fun j => ‖v j‖)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2

theorem aux_le_lem_8406 (sh : mvpolyComplexDerivDef_4) (aux_sym_1403 : mvpolyPolyComplexDef_9) (hC : C.mvpolyEvalDef_9) {B : X → ℝ} (hB : C.AuxNs670 B)
    {δ : ℝ} (h : C.auxDef_8461 B δ) : 0 ≤ δ := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 hC.1
  rw [← AuxNs329.aux_eq_lem_10858 ξ] at hξ
  obtain ⟨c, hc⟩ := complex_sum_ne_zero_lem_2 W (hC.2.2.2 fun _ => ξ 0) fun x hx => (hB x hx.1).1
  have hw : C.AuxNs3221 fun x => ∑ j, c j * W j x :=
    sum_of_complex_lem_22 fun j _ => aux_lem_8303 (of_complex_lem_250 _) (hW j)
  obtain ⟨aux_sym_8921, hT⟩ := complex_norm_eq_zero_of_mvpoly_lem sh aux_sym_1403 hC hw hξ hc
  refine le_of_complex_lem_98 sh hC aux_sym_8921 h hT (c := Real.log (1 + aux_sym_1914 c)) fun z hz x hx => ?_
  have aux_sym_8036 : ∑ j, c j * W j x ≠ 0 := fun h0 => hz ⟨x, hx, h0⟩
  obtain ⟨hpos, h_step_24503⟩ := hB x hx.1
  rw [h_step_24503, ← Real.log_mul hpos.ne' (lt_of_complex_lem_25 c).ne']
  refine Real.log_le_log (pow_pos (norm_pos_iff.2 aux_sym_8036) 2) ((norm_sum_le_lem_9 c _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos.le

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
