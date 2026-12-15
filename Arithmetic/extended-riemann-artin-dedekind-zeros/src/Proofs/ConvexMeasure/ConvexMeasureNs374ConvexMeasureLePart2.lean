module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmetic2130
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def IsConvexMeasureLePred52 (η β a Δ : ℝ) : Finset ℕ :=
  (Finset.range (⌈(a + Δ) / η⌉₊ + 1)).filter fun s => a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ

noncomputable def expSumDef_4 (η β a Δ : ℝ) (ψ : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * ∑ s ∈ IsConvexMeasureLePred52 η β a Δ, Real.exp ((s : ℝ) * η / 2) * coreArithmeticDef_2130 η ψ s u

noncomputable def sumDef_600 (η β : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), ψ k

open scoped Classical in
noncomputable def convexMeasureDef_304 {κ : Type*} [Fintype κ] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (convexMeasureDef_462 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ) (w : κ → ℕ → ℝ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with convexMeasureDef_462 i = τ, ∑ s ∈ S i,
    w i s * coreArithmeticDef_2130 η (φ τ ⌊(s : ℝ) * η⌋₊ (num i)) s u

open scoped Classical in
noncomputable def convexMeasureDef_786 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_lt_hyp_930 : G) (n s : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => if h_lt_hyp_930 = τ then coreArithmeticDef_2130 η (φ τ ⌊(s : ℝ) * η⌋₊ n) s u else 0

noncomputable def IsSumIntegralLePred2 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range R, if (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ then
    (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ else 0

end ArtinDedekindLSeries.ConvexMeasureNs374
