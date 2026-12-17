module

public import Proofs.Integration.IntegralComplexExp
public import Proofs.Measure.MeasureIntegralExpLe

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem exp_of_complex_lem_5 {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_6429 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) :
    finsetSumDef_50 η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expDef_58 ε T Δ i.2) (fun i : G × Fin R => finsetDef_172 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => integralComplexDef_4 φ η β ε T Δ γ ψ i.1 i.2 * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) =
      fun τ u => expDef_69 ε T Δ c1 * expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R) τ u := by
  classical
  funext τ u
  have hfl : ∀ r : ℕ, ∀ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold finsetDef_172 at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine aux_eq_lem_10441 (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have he : ∀ u : ℝ, Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := fun u => by
    rw [← Real.exp_add]; simp
  calc finsetSumDef_50 η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expDef_58 ε T Δ i.2) (fun i : G × Fin R => finsetDef_172 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => integralComplexDef_4 φ η β ε T Δ γ ψ i.1 i.2 * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) τ u
      = ∑ r : Fin R, ∑ s ∈ finsetDef_172 η β (((r : ℕ) : ℝ) * Δ) Δ,
          integralComplexDef_4 φ η β ε T Δ γ ψ τ r * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            aux_sym_7892 η (φ τ ⌊(s : ℝ) * η⌋₊ (expDef_58 ε T Δ r)) s u := by
        unfold finsetSumDef_50
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ h
          simp [h]
        · simp
    _ = ∑ r ∈ Finset.range R, ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ,
          integralComplexDef_4 φ η β ε T Δ γ ψ τ r * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            aux_sym_7892 η (φ τ ⌊(s : ℝ) * η⌋₊ (expDef_58 ε T Δ r)) s u :=
        Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s ∈ finsetDef_172 η β ((r : ℝ) * Δ) Δ,
          integralComplexDef_4 φ η β ε T Δ γ ψ τ r * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            aux_sym_7892 η (φ τ ⌊(s : ℝ) * η⌋₊ (expDef_58 ε T Δ r)) s u) R
    _ = ∑ r ∈ Finset.range R, expDef_69 ε T Δ c1 * (Real.exp (u / 2) *
          (integralComplexDef_4 φ η β ε T Δ γ ψ τ r * auxDef_2118 φ η β ε T Δ τ r u)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold auxDef_2118 expSumDef_5 auxDef_11451
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hfl r s hs]
        calc _ = integralComplexDef_4 φ η β ε T Δ γ ψ τ r * expDef_69 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
              aux_sym_7892 η (φ τ ⌊(r : ℝ) * Δ⌋₊ (expDef_58 ε T Δ r)) s u *
                (Real.exp (u / 2) * Real.exp (-(u / 2))) := by rw [he, mul_one]
          _ = _ := by ring
    _ = expDef_69 ε T Δ c1 * expDef_29 (complexFinsetSumDef φ η β ε T Δ γ ψ R) τ u := by
        unfold expDef_29 complexFinsetSumDef
        rw [Finset.mul_sum, Finset.mul_sum]

end aux_sym_10207.AuxNs1330
