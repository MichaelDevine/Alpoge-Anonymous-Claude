module

public import Proofs.Measure.MeasureIntegralComplex21

@[expose] public section

namespace aux_sym_10207.AuxNs1330

variable {G : Type*} [Group G] [Fintype G]

noncomputable def expDef_58 (ε T Δ : ℝ) (r : ℕ) : ℕ :=
  ⌈Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε⌉₊

noncomputable def auxDef_11451 (φ : G → ℕ → ℕ → ℕ → ℝ) (ε T Δ : ℝ) (τ : G) (r : ℕ) : ℕ → ℝ :=
  φ τ ⌊(r : ℝ) * Δ⌋₊ (expDef_58 ε T Δ r)

noncomputable def auxDef_2118 (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ : ℝ) (τ : G) (r : ℕ) : ℝ → ℝ :=
  expSumDef_5 η β ((r : ℝ) * Δ) Δ (auxDef_11451 φ ε T Δ τ r)

noncomputable def integralComplexDef_4 (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (τ : G)
    (r : ℕ) : ℝ :=
  (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u) /
    ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, auxDef_2118 φ η β ε T Δ τ r u

noncomputable def complexFinsetSumDef (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (R : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => ∑ r ∈ Finset.range R, integralComplexDef_4 φ η β ε T Δ γ ψ τ r * auxDef_2118 φ η β ε T Δ τ r u

noncomputable def expDef_69 (ε T Δ c1 : ℝ) : ℝ :=
  Real.exp (ε * T) * c1 / (40 * Δ * ε)

end aux_sym_10207.AuxNs1330
