module

public import Proofs.Measure.MeasurableMeasureIntegral70
public import Proofs.Measure.MeasureIntegralGalois4

@[expose] public section

namespace aux_sym_10207.AuxNs4591

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def integralComplexDef_5 (T : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (z * u)

noncomputable def aux_decl_489 (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (y : ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u

noncomputable def complexSumDef_76 (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (z : ℂ) : ℂ :=
  ∑ τ : G, integralComplexDef_5 T (F (σ * τ)) z * integralComplexDef_5 T (F τ) (-z)

end aux_sym_10207.AuxNs4591
