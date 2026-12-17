import Proofs.Measure.MeasureComplexNhds3
import Proofs.Measure.MeasureMvpolyComplex5

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5640
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U V : aux_sym_2191 X n} {J : X → ℂ} {π : X' → X}

private theorem aux_lem_16199 (h : U.auxDef_8378 V J) (hπ : U.AuxNs151 π d) : V.AuxNs151 π d :=
  ⟨hπ.1.mono (aux_subset_lem_88 h), fun x hx => hπ.2 x (aux_subset_lem_88 h hx)⟩

private theorem aux_lem_27815 (h : U.auxDef_8378 V J) (j : Fin n) : V.AuxNs3221 fun x => U.p x j := by
  have := h.2.2.2.1 _ (mvpoly_eval_of_complex_lem_5 (U := U) (MvPolynomial.X j))
  simpa only [MvPolynomial.eval_X] using this

theorem aux_sym_8271 (sh : mvpolyComplexDerivDef_4) (co : AuxNs6112) (hU : U.mvpolyEvalDef_9) (h : U.auxDef_8378 V J) (hπ : U.AuxNs151 π d)
    (f : X' → ℂ) : ((aux_sym_23 U V).pull π).aux_sym_8435 f ↔ (V.pull π).aux_sym_8435 f := by
  have hV := aux_lem_16199 h hπ
  have hc : ContinuousOn π (π ⁻¹' V.Ω) := hV.1.continuousOn
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (aux_subset_lem_88 h)
  constructor
  · intro hf
    have hl : eventuallyNhdsDef_9 (aux_sym_23 (U.pull π) (V.pull π)) := by
      refine of_nhds_lem_2 sh (co n X X' U π d hU hπ).1 hs fun z hz => ?_
      have hz' : ContinuousWithinAt π (π ⁻¹' U.Ω) z := hπ.1.continuousOn z (hs hz)
      exact hz'.tendsto_nhdsWithin (fun _ hy => hy) (nhds_mem_lem sh hU h hz)
    exact aux_lem_21110 hl rfl (fun j => aux_lem_23037 hc (aux_lem_27815 h j).1) hf
  · intro hf
    exact aux_lem_21110 (aux_lem_8630 sh (co n X X' V π d h.1 hV).1) rfl
      (fun j => aux_lem_23037 (W := aux_sym_23 U V) hc (aux_lem_23835 h j)) hf

theorem of_complex_lem_220 (sh : mvpolyComplexDerivDef_4) (co : AuxNs6112) (hU : U.mvpolyEvalDef_9) (h : U.auxDef_8378 V J) (hπ : U.AuxNs151 π d)
    {f : X' → ℂ} (hf : (U.pull π).AuxNs3221 f) : (V.pull π).AuxNs3221 f := by
  have hV := aux_lem_16199 h hπ
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (aux_subset_lem_88 h)
  have hm := (co n X X' V π d h.1 hV).2.2.2.1
  refine of_mvpoly_eval_lem_6 hs (fun z hz => hU.2.1 _ (hs hz)) (fun j => hm _ (aux_lem_27815 h j))
    (hm _ (h.2.2.2.1 _ (mvpoly_eval_lem_25 hU.2.1))) hf ((aux_sym_8271 sh co hU h hπ f).1 ?_)
  exact aux_lem_27718 hs hf.1

end AuxNs5640

theorem aux_lem_28997 : auxDef_4964 := by
  intro _ aux_sym_9445 sh co _ n X _ U V J hU h
  have hd := aux_subset_lem_3 sh hU h
  refine ⟨⟨h.1, h.2.1, ?_⟩, hd, fun X' _ π d hπ => ⟨AuxNs5640.aux_lem_16199 h hπ,
    AuxNs5640.aux_subset_lem_121 hπ.1 hd, AuxNs5640.aux_sym_8271 sh co hU.1 h hπ,
    fun _ hf => AuxNs5640.of_complex_lem_220 sh co hU.1 h hπ hf⟩⟩
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, h_step_54887, -⟩ := h.2.2.1
  rw [h_step_54887] at hx ⊢
  exact AuxNs5640.ne_zero_of_complex_lem_76 aux_sym_9445 sh hU hg.1 ⟨x, hx⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
