module

public import Proofs.CoreArithmetic.ConvexMeasureNs374Exp54
public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLe

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem exp_eq_lem_100 {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_step_hyp_7330 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) :
    convexMeasureDef_304 η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expDef_54 ε T Δ i.2) (fun i : G × Fin R => IsConvexMeasureLePred52 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => coreArithmeticDef_892 φ η β ε T Δ γ ψ i.1 i.2 * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) =
      fun τ u => expDef_62 ε T Δ c1 * expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R) τ u := by
  classical
  funext τ u
  have hfl : ∀ r : ℕ, ∀ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold IsConvexMeasureLePred52 at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine convex_measure_eq_lem_4694 (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have he : ∀ u : ℝ, Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := fun u => by
    rw [← Real.exp_add]; simp
  calc convexMeasureDef_304 η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expDef_54 ε T Δ i.2) (fun i : G × Fin R => IsConvexMeasureLePred52 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => coreArithmeticDef_892 φ η β ε T Δ γ ψ i.1 i.2 * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) τ u
      = ∑ r : Fin R, ∑ s ∈ IsConvexMeasureLePred52 η β (((r : ℕ) : ℝ) * Δ) Δ,
          coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            coreArithmeticDef_2130 η (φ τ ⌊(s : ℝ) * η⌋₊ (expDef_54 ε T Δ r)) s u := by
        unfold convexMeasureDef_304
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ h
          simp [h]
        · simp
    _ = ∑ r ∈ Finset.range R, ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ,
          coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            coreArithmeticDef_2130 η (φ τ ⌊(s : ℝ) * η⌋₊ (expDef_54 ε T Δ r)) s u :=
        Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s ∈ IsConvexMeasureLePred52 η β ((r : ℝ) * Δ) Δ,
          coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            coreArithmeticDef_2130 η (φ τ ⌊(s : ℝ) * η⌋₊ (expDef_54 ε T Δ r)) s u) R
    _ = ∑ r ∈ Finset.range R, expDef_62 ε T Δ c1 * (Real.exp (u / 2) *
          (coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * coreArithmeticDef_454 φ η β ε T Δ τ r u)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold coreArithmeticDef_454 expSumDef_4 coreArithmeticDef_2360
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hfl r s hs]
        calc _ = coreArithmeticDef_892 φ η β ε T Δ γ ψ τ r * expDef_62 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
              coreArithmeticDef_2130 η (φ τ ⌊(r : ℝ) * Δ⌋₊ (expDef_54 ε T Δ r)) s u *
                (Real.exp (u / 2) * Real.exp (-(u / 2))) := by rw [he, mul_one]
          _ = _ := by ring
    _ = expDef_62 ε T Δ c1 * expDef_22 (coreArithmeticDef_326 φ η β ε T Δ γ ψ R) τ u := by
        unfold expDef_22 coreArithmeticDef_326
        rw [Finset.mul_sum, Finset.mul_sum]

end ArtinDedekindLSeries.ConvexMeasureNs374
