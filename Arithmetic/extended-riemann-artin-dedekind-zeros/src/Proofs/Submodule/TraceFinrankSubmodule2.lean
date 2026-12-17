module

public import Proofs.Finrank.FinrankSubgroupComplex
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Module

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module LinearMap

theorem aux_sym_9931 : auxDef_14192 := by
  intro G _ _ V _ _ _ ρ c hc
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ V, T = ρ c := ⟨_, rfl⟩
  have h_step_23329 : ∀ v : V, T (T v) = v := by
    intro v
    have h : ρ (c * c) v = v := by rw [hc, map_one, Module.End.one_apply]
    rwa [map_mul, Module.End.mul_apply, ← hT] at h
  obtain ⟨P, hP⟩ : ∃ P : Module.End ℂ V, P = (2 : ℂ)⁻¹ • (1 + T) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Module.End ℂ V, Q = (2 : ℂ)⁻¹ • (1 - T) := ⟨_, rfl⟩
  have h_step_22719 : ∀ v : V, P v = (2 : ℂ)⁻¹ • (v + T v) := by
    intro v; rw [hP]; rfl
  have h_step_40344 : ∀ v : V, Q v = (2 : ℂ)⁻¹ • (v - T v) := by
    intro v; rw [hQ]; rfl
  have hPi : IsIdempotentElem P := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_step_22719, h_step_22719, map_smul, map_add, h_step_23329]
    module
  have hQi : IsIdempotentElem Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_step_40344, h_step_40344, map_smul, map_sub, h_step_23329]
    module
  have hsum : (1 : Module.End ℂ V) = P + Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.one_apply, LinearMap.add_apply, h_step_22719, h_step_40344]
    module
  have hdiff : T = P - Q := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sub_apply, h_step_22719, h_step_40344]
    module
  have h_step_28736 : trace ℂ V P = (finrank ℂ (range P) : ℂ) := hPi.isProj_range.trace
  have h_step_50853 : trace ℂ V Q = (finrank ℂ (range Q) : ℂ) := hQi.isProj_range.trace
  refine ⟨finrank ℂ (range P), finrank ℂ (range Q), ?_, ?_, ?_⟩
  · rw [Representation.char_one, ← LinearMap.trace_one, hsum, map_add, h_step_28736, h_step_50853]
  · change trace ℂ V (ρ c) = _
    rw [← hT, hdiff, map_sub, h_step_28736, h_step_50853]
  · refine Submodule.finrank_mono fun v aux_sym_6589 => ⟨v, ?_⟩
    have hv' : T v = v := by rw [hT]; exact (Representation.mem_invariants ρ v).1 aux_sym_6589 c
    rw [h_step_22719, hv']
    module

end aux_sym_10207
