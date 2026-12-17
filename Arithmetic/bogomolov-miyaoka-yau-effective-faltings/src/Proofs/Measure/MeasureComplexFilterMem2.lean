import Proofs.Measure.MeasureIntegralComplexMem

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6309
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : aux_sym_2191 X n} {J f : X → ℂ} {φ : X → ℝ}

theorem AuxNs489.aux_lem_29656 (sh : mvpolyComplexDerivDef_4) (rem : integralComplexDerivDef_13) (h : AuxNs489 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.aux_decl_379 φ) : ∃ g ∈ Y.aux_decl_379 φ, EqOn g f Z.Ω := by
  obtain ⟨hf₁, -, C, hC⟩ := hf
  obtain ⟨G, hG, hG₀, hGf⟩ := h.eq_zero_of_continuous_norm_lem_2 sh rem hf₁ hφ hC
  refine ⟨G, ⟨hG, hG₀, C, fun x hx => ?_⟩, hGf⟩
  have c₁ : ContinuousOn (fun y => ‖G y‖ ^ 2) Y.Ω := ((sh n X Y h.left).2.2.2.2.2.1 G hG).norm.pow 2
  have c₂ : ContinuousOn (fun y => C * Real.exp (φ y)) Y.Ω := continuousOn_const.mul hφ.rexp
  exact ContinuousWithinAt.closure_le (h.dense hx) ((c₁ x hx).mono h.aux_lem_270) ((c₂ x hx).mono h.aux_lem_270)
    fun y hy => by rw [hGf hy]; exact hC y hy

theorem AuxNs489.eq_of_continuous_lem (sh : mvpolyComplexDerivDef_4) (aux_sym_9440 : AuxNs1467) (rem : integralComplexDerivDef_13) (h : AuxNs489 Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.aux_decl_379 φ) = dim (Y.aux_decl_379 φ) := by
  have on : ∀ g : X → ℂ, EqOn g (g * Z.Ω.indicator 1) Z.Ω := fun g x hx => by simp [hx]
  have off : ∀ g : X → ℂ, ∀ x ∉ Z.Ω, (g * Z.Ω.indicator 1 : X → ℂ) x = 0 := fun g x hx => by simp [hx]
  refine eq_of_submodule_complex_lem_4 (Z.Ω.indicator 1) ((aux_sym_9440 n X Y h.left).2.2.1 φ) (Subset.antisymm ?_ fun f hf => ?_) ?_
  · rintro _ ⟨g, ⟨hg, -, C, hC⟩, rfl⟩
    exact ⟨aux_lem_27348 (h.aux_sym_5811 hg) (on g), off g, C, fun x hx => by simpa [hx] using hC x (h.aux_lem_270 hx)⟩
  · obtain ⟨g, hg, e⟩ := h.aux_lem_29656 sh rem hφ hf
    refine ⟨g, hg, funext fun x => ?_⟩
    by_cases hx : x ∈ Z.Ω
    · exact (on g hx).symm.trans (e hx)
    · exact (off g x hx).trans (hf.2.1 x hx).symm
  · exact fun g hg e => h.aux_eq_zero_lem_13 sh hg.1 hg.2.1 fun x hx => (on g hx).trans (congrFun e x)

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6309
