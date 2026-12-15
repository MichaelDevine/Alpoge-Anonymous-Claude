module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

variable {G : Type*} [Group G] [Fintype G]

noncomputable def expDef_54 (ε T Δ : ℝ) (r : ℕ) : ℕ :=
  ⌈Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε⌉₊

noncomputable def coreArithmeticDef_2360 (φ : G → ℕ → ℕ → ℕ → ℝ) (ε T Δ : ℝ) (τ : G) (r : ℕ) : ℕ → ℝ :=
  φ τ ⌊(r : ℝ) * Δ⌋₊ (expDef_54 ε T Δ r)

noncomputable def coreArithmeticDef_454 (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ : ℝ) (τ : G) (r : ℕ) : ℝ → ℝ :=
  expSumDef_4 η β ((r : ℝ) * Δ) Δ (coreArithmeticDef_2360 φ ε T Δ τ r)

noncomputable def coreArithmeticDef_892 (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (τ : G)
    (r : ℕ) : ℝ :=
  (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u) /
    ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, coreArithmeticDef_454 φ η β ε T Δ τ r u

noncomputable def coreArithmeticDef_326 (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (R : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => ∑ r ∈ Finset.range R, coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * coreArithmeticDef_454 φ η β ε T Δ τ r u

noncomputable def expDef_62 (ε T Δ c1 : ℝ) : ℝ :=
  Real.exp (ε * T) * c1 / (40 * Δ * ε)

end ArtinDedekindLSeries.ConvexMeasureNs374
