import Proofs.Measure.MeasureLinearMapComplexNeZero

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6187

theorem aux_lem_2490 (aux_sym_1403 : mvpolyPolyComplexDef_9) (en : complexOptionDef_16) (el : integralMvpolyComplexDef) {X : Type} [TopologicalSpace X]
    {C : aux_sym_2191 X 1} (hC : C.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : C.AuxNs627 φ) : C.auxDef_8461 φ (C.aux_sym_327 φ) := by
  obtain ⟨k, β, e, σ, r, hE⟩ := en X C hC
  obtain ⟨-, -, -, horder, aux_sym_8921, -⟩ := el X C k β e σ r hC hE
  choose a ha using fun i => horder φ i hφ
  have h := aux_sym_8921 φ a ((aux_sym_1403 1 X C hC).2.2.2.2.2.2.2.2 φ hφ).1 ha
  rwa [aux_eq_lem_6499 hC.1 h]

end AuxNs6187

open AuxNs6187 in
theorem aux_lem_11182 : auxDef_13532 := by
  intro sh _ aux_sym_1403 en el X _ C hC
  refine ⟨fun _ _ => aux_eq_lem_6499 hC.1, aux_eq_lem_6499 hC.1 (aux_lem_4288 sh hC), fun f hf h₀ => ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 hC.1
    have h_step_26704 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := by
      rwa [show (fun _ : Fin 1 => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)]
    exact aux_eq_lem_6499 hC.1 (complex_norm_eq_zero_of_mvpoly_lem sh aux_sym_1403 hC hf h_step_26704 fun x hx => h₀ x hx.1).1
  · exact aux_le_lem_8406 sh aux_sym_1403 hC hB (aux_lem_2490 aux_sym_1403 en el hC (Submodule.subset_span hB))
  · have h := aux_lem_2490 aux_sym_1403 en el hC hφ
    refine ⟨h, fun c => aux_eq_lem_6499 hC.1 (aux_lem_18008 hC c h), fun ψ hψ => ?_, fun X' _ π d hπ =>
      aux_eq_lem_6499 (C := C.pull π) hC.1 (aux_lem_4507 hC h hπ)⟩
    have h' := aux_lem_2490 aux_sym_1403 en el hC hψ
    exact ⟨aux_eq_lem_6499 hC.1 (aux_lem_24473 hC h h'), fun ⟨_, hc⟩ =>
      le_of_complex_lem_98 sh hC h h' finite_empty fun _ _ x hx => hc x hx.1⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
