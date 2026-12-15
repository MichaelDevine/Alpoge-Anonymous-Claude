module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCombinatoricsGraph596
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Module

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module LinearMap

theorem artin_galois_exists_lem_944 : IsCardExistsPred142 := by
  intro G _ _ V _ _ _ ρ c hc
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ V, T = ρ c := ⟨_, rfl⟩
  have h_step_hyp_26376 : ∀ v : V, T (T v) = v := by
    intro v
    have h : ρ (c * c) v = v := by rw [hc, map_one, Module.End.one_apply]
    rwa [map_mul, Module.End.mul_apply, ← hT] at h
  obtain ⟨P, hP⟩ : ∃ P : Module.End ℂ V, P = (2 : ℂ)⁻¹ • (1 + T) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Module.End ℂ V, Q = (2 : ℂ)⁻¹ • (1 - T) := ⟨_, rfl⟩
  have h_step_hyp_25710 : ∀ v : V, P v = (2 : ℂ)⁻¹ • (v + T v) := by
    intro v; rw [hP]; rfl
  have h_eq_hyp_7032 : ∀ v : V, Q v = (2 : ℂ)⁻¹ • (v - T v) := by
    intro v; rw [hQ]; rfl
  have hPi : IsIdempotentElem P := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_step_hyp_25710, h_step_hyp_25710, map_smul, map_add, h_step_hyp_26376]
    module
  have hQi : IsIdempotentElem Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_eq_hyp_7032, h_eq_hyp_7032, map_smul, map_sub, h_step_hyp_26376]
    module
  have hsum : (1 : Module.End ℂ V) = P + Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.one_apply, LinearMap.add_apply, h_step_hyp_25710, h_eq_hyp_7032]
    module
  have hdiff : T = P - Q := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sub_apply, h_step_hyp_25710, h_eq_hyp_7032]
    module
  have h_eq_zero_hyp_86 : trace ℂ V P = (finrank ℂ (range P) : ℂ) := hPi.isProj_range.trace
  have h_step_hyp_57456 : trace ℂ V Q = (finrank ℂ (range Q) : ℂ) := hQi.isProj_range.trace
  refine ⟨finrank ℂ (range P), finrank ℂ (range Q), ?_, ?_, ?_⟩
  · rw [Representation.char_one, ← LinearMap.trace_one, hsum, map_add, h_eq_zero_hyp_86, h_step_hyp_57456]
  · change trace ℂ V (ρ c) = _
    rw [← hT, hdiff, map_sub, h_eq_zero_hyp_86, h_step_hyp_57456]
  · refine Submodule.finrank_mono fun v core_arithmetic_eq_lem_15176 => ⟨v, ?_⟩
    have hv' : T v = v := by rw [hT]; exact (Representation.mem_invariants ρ v).1 core_arithmetic_eq_lem_15176 c
    rw [h_step_hyp_25710, hv']
    module

end ArtinDedekindLSeries
