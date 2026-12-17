module

public import Proofs.Measure.MeasureIntegralPrime6
public import Proofs.Measure.MeasurableMeasureIntegral70

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def finsetDef_172 (η β a Δ : ℝ) : Finset ℕ :=
  (Finset.range (⌈(a + Δ) / η⌉₊ + 1)).filter fun s => a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ

noncomputable def expSumDef_5 (η β a Δ : ℝ) (ψ : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * ∑ s ∈ finsetDef_172 η β a Δ, Real.exp ((s : ℝ) * η / 2) * aux_sym_7892 η ψ s u

noncomputable def finsetSumDef_143 (η β : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), ψ k

open scoped Classical in
noncomputable def finsetSumDef_50 {κ : Type*} [Fintype κ] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (aux_sym_5829 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ) (w : κ → ℕ → ℝ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with aux_sym_5829 i = τ, ∑ s ∈ S i,
    w i s * aux_sym_7892 η (φ τ ⌊(s : ℝ) * η⌋₊ (num i)) s u

open scoped Classical in
noncomputable def auxDef_12545 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_step_23458 : G) (n s : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => if h_step_23458 = τ then aux_sym_7892 η (φ τ ⌊(s : ℝ) * η⌋₊ n) s u else 0

noncomputable def integralComplexFinsetDef (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range R, if (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ then
    (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ else 0

end aux_sym_10207.AuxNs1330
