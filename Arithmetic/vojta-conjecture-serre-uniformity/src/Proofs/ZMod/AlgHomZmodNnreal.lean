import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

theorem aux_lem_28750 : zmodPrimeNnrealDef_2 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have h_step_42058 : AuxNs2909 (aux_sym_27 p j ∘ E) := hE.comp (zmod_lem_146 hj)
  have hi' : Indep (aux_sym_27 p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (aux_sym_27 p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := h_step_42058.aux_lem_17258 hi'
  have hG := L.good j
  have aux_sym_2841 : AuxStruct273 (AuxStruct245 D η l j) := of_nnreal_lem_153 fun _ => (aux_sym_5666.const 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1
  obtain ⟨aux_sym_2786, aux_sym_3123, on, -⟩ := aux_sym_158 ⟨hG.aux_sym_2841.aux_sym_3123 _ h_step_42058, (hG.aux_sym_2841.eqv.aux_sym_35 h_step_42058).on hB.ge⟩
    ⟨aux_sym_2841.aux_sym_3123 _ h_step_42058, (aux_sym_2841.eqv.aux_sym_35 h_step_42058).on hB.ge⟩ ((hG.aux_sym_292 h h_step_42058).1.trans hB.top.symm)
  have keep := nnreal_eq_lem_75 p hc' aux_sym_2786 (fun v => (aux_eq_zero_lem_1848 aux_sym_2786 ⟨hG.aux_sym_2841.aux_sym_3123 _ h_step_42058, (hG.aux_sym_2841.eqv.aux_sym_35 h_step_42058).on hB.ge⟩
    ⟨aux_sym_3123, on⟩ ((hy v).aux_sym_90 hZ')).1) α s
  simp only [aux_sym_6687.up, aux_sym_7494 (α • _), aux_sym_7494 (((k : ℝ≥0) * α) • _)]
  exact keep

end aux_sym_5167.E.AuxNs6906
