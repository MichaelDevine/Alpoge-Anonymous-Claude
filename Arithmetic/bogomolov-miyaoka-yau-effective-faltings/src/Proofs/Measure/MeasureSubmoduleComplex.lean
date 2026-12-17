import Proofs.Convex.ConvexMeasureMvpolyEq
import Proofs.Measure.MeasureFilterDistEq7

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs2809
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : aux_sym_2191 X n} {π : X' → X}

theorem aux_lem_6203 (hU : U.mvpolyEvalDef_9) (hπ : U.AuxNs151 π d) : (U.pull π).mvpolyEvalDef_9 := by
  refine ⟨hU.1, fun z hz => hU.2.1 _ hz, ?_, fun ξ => ?_⟩
  · have hq := aux_lem_3957 (ϖ := U.Ω.restrictPreimage π) hU.2.2.1
      (fun ξ _ => ((hU.2.2.2 ξ).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩)
      (hπ.1.isCoveringMap_restrictPreimage.isCoveringMapOn.mono (subset_univ _))
    exact hq
  · exact (hU.2.2.2 ξ).preimage' fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)

theorem aux_eq_lem_4986 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (hπ : U.AuxNs151 π d) : (U.pull π).aux_sym_377 = d * U.aux_sym_377 := by
  obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 hU.1
  rw [← (sh n X' _ (aux_lem_6203 hU hπ)).2.1 ξ hξ, ← (sh n X U hU).2.1 ξ hξ]
  have h := aux_eq_lem_6831 (hU.2.2.2 ξ) fun x hx => hπ.2 x hx.1
  have e : (U.pull π).aux_sym_124 ξ = π ⁻¹' U.aux_sym_124 ξ := rfl
  rw [e, ncard_def, h, ← (hU.2.2.2 ξ).cast_ncard_eq, ← Nat.cast_mul, ENat.toNat_natCast]

theorem aux_lem_12490 (hπ : U.AuxNs151 π d) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X'} (h : (U.pull π).auxDef_2664 O σ) :
    U.auxDef_2664 O (π ∘ σ) :=
  ⟨h.1, hπ.1.continuousOn.comp h.2.1 fun ξ hξ => (h.2.2 ξ hξ).1, h.2.2⟩

theorem aux_lem_23037 (hπ : U.AuxNs151 π d) {f : X → ℂ} (hf : U.aux_sym_8435 f) : (U.pull π).aux_sym_8435 (f ∘ π) :=
  fun O _ h => hf O _ (aux_lem_12490 hπ h)

theorem of_complex_lem_220 (hπ : U.AuxNs151 π d) {f : X → ℂ} (hf : U.AuxNs3221 f) : (U.pull π).AuxNs3221 (f ∘ π) := by
  obtain ⟨aux_sym_5811, a, C, h⟩ := hf
  exact ⟨aux_lem_23037 hπ aux_sym_5811, a, C, fun z hz => h _ hz⟩

theorem aux_lem_22626 (hπ : U.AuxNs151 π d) {B : X → ℝ} (hB : U.AuxNs670 B) : (U.pull π).AuxNs670 (B ∘ π) := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, fun i => W i ∘ π, fun i => of_complex_lem_220 hπ (hW i), fun z hz => h _ hz⟩

theorem aux_lem_12874 (hπ : U.AuxNs151 π d) {φ : X → ℝ} (hφ : U.AuxNs627 φ) : (U.pull π).AuxNs627 (φ ∘ π) := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact Submodule.subset_span (aux_lem_22626 hπ hB)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem of_complex_lem_794 (hπ : U.AuxNs151 π d) {V : aux_sym_2191 X n} {J : X → ℂ} (hd : 0 < d) (hV : U.auxDef_8378 V J)
    (hm : ∀ f, (U.pull π).AuxNs3221 f → (V.pull π).AuxNs3221 f) : (U.pull π).auxDef_8378 (V.pull π) (J ∘ π) := by
  obtain ⟨hs, ⟨x, hx⟩, ⟨h, hh, h_step_54887, hp⟩, -, aux_sym_5952, hJ₀, aux_sym_6395⟩ := hV
  have hsub : V.Ω ⊆ U.Ω := h_step_54887 ▸ sep_subset _ _
  have h_step_27116 : V.AuxNs151 π d := ⟨hπ.1.mono hsub, fun y hy => hπ.2 y (hsub hy)⟩
  refine ⟨aux_lem_6203 hs h_step_27116, ?_, ⟨h ∘ π, of_complex_lem_220 hπ hh, ?_, fun i => ?_⟩, hm, of_complex_lem_220 h_step_27116 aux_sym_5952,
    fun z hz => hJ₀ _ hz, fun O σ hσ ξ hξ hz => aux_sym_6395 O _ (aux_lem_12490 hπ hσ) ξ hξ hz⟩
  · obtain ⟨z, hz⟩ : (π ⁻¹' {x}).Nonempty := by
      rw [← encard_pos, h_step_27116.2 x hx]
      exact_mod_cast hd
    exact ⟨z, show π z ∈ V.Ω from (mem_singleton_iff.mp hz).symm ▸ hx⟩
  · change π ⁻¹' V.Ω = _
    rw [h_step_54887]
    rfl
  · obtain ⟨f, hf, he⟩ := hp i
    exact ⟨f ∘ π, of_complex_lem_220 hπ hf, fun z hz => he _ hz⟩

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs2809
