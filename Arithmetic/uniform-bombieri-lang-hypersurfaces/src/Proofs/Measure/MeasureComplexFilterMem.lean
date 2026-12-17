import Proofs.Measure.MeasureIntegralComplexMem

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6309
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : aux_sym_2191 X n} {J f : X → ℂ} {φ : X → ℝ}

omit [TopologicalSpace X] in
private theorem aux_mem_lem_2760 {A B : Set X} {x : X} (hx : x ∈ A \ (A \ B)) : x ∈ B := by
  by_contra hB
  exact hx.2 ⟨hx.1, hB⟩

private theorem continuous_exp_lem_7 {A : Set X} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) A :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)

private theorem AuxNs489.norm_exp_of_continuous_lem (sh : mvpolyComplexDerivDef_4) (h : AuxNs489 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : Z.aux_sym_8435 f) : Z.aux_sym_127 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      Y.aux_sym_127 fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
  have hc : ContinuousOn f Z.Ω := (sh n X Z h.right).2.2.2.2.2.1 f hf
  have hg : ContinuousOn (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) Z.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hc.enorm).ennreal_mul (continuous_exp_lem_7 (hφ.mono h.aux_lem_270))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) fun _ _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  rw [h.aux_sym_10508 _ hg]
  refine aux_sym_10235 fun x _ => ?_
  simp only [enorm_mul, mul_pow]
  ring

theorem AuxNs489.eq_of_continuous_lem_7 (sh : mvpolyComplexDerivDef_4) (rem : integralComplexDerivDef_13) (h : AuxNs489 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.aux_decl_76 φ) : ∃ g ∈ Y.aux_decl_76 φ, ∀ x ∈ Z.Ω, g x = f x * J x := by
  have hm : Y.aux_sym_127 (fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤ := by
    rw [← h.norm_exp_of_continuous_lem sh hφ hf.1]
    exact hf.2.2
  obtain ⟨g, hg, hg₀, he⟩ := h.eq_zero_of_continuous_norm_lem_3 sh rem (aux_sym_8660 hf.1 h.fld_1617) hφ hm
  refine ⟨g, ⟨hg, hg₀, lt_of_eq_of_lt (eq_of_measure_lem_14 h.null fun x hx => ?_) hm⟩, he⟩
  rw [he (aux_mem_lem_2760 hx)]

theorem AuxNs489.indicator_mem_of_continuous_lem (sh : mvpolyComplexDerivDef_4) (h : AuxNs489 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Y.aux_decl_76 φ) : f * Z.Ω.indicator J⁻¹ ∈ Z.aux_decl_76 φ := by
  have aux_sym_5811 : Z.aux_sym_8435 (f * Z.Ω.indicator J⁻¹) :=
    aux_lem_27348 (aux_sym_8660 (h.aux_sym_5811 hf.1) (aux_lem_14905 h.fld_1617 h.aux_sym_2085)) fun x hx => by
      simp [indicator_of_mem hx]
  refine ⟨aux_sym_5811, fun x hx => by simp [indicator_of_notMem hx], ?_⟩
  rw [h.norm_exp_of_continuous_lem sh hφ aux_sym_5811]
  refine lt_of_eq_of_lt (eq_of_measure_lem_14 h.null fun x hx => ?_) hf.2.2
  have h_step_48475 := aux_mem_lem_2760 hx
  simp [indicator_of_mem h_step_48475, h.aux_sym_2085 x h_step_48475]

theorem AuxNs489.eq_of_continuous_lem_16 (sh : mvpolyComplexDerivDef_4) (aux_sym_9440 : AuxNs1467) (rem : integralComplexDerivDef_13) (h : AuxNs489 Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.aux_decl_76 φ) = dim (Y.aux_decl_76 φ) := by
  refine eq_of_submodule_complex_lem_4 (Z.Ω.indicator J⁻¹) ((aux_sym_9440 n X Y h.left).2.1 _ (continuous_exp_lem_7 hφ)) ?_ ?_
  · refine Subset.antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.indicator_mem_of_continuous_lem sh hφ hg
    · obtain ⟨g, hg, he⟩ := h.eq_of_continuous_lem_7 sh rem hφ hf
      refine ⟨g, hg, funext fun x => ?_⟩
      by_cases hx : x ∈ Z.Ω
      · simp [indicator_of_mem hx, he x hx, h.aux_sym_2085 x hx]
      · simp [indicator_of_notMem hx, hf.2.1 x hx]
  · refine fun g hg h₀ => h.aux_eq_zero_lem_13 sh hg.1 hg.2.1 fun x hx => ?_
    simpa [indicator_of_mem hx, h.aux_sym_2085 x hx] using congrFun h₀ x

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6309
