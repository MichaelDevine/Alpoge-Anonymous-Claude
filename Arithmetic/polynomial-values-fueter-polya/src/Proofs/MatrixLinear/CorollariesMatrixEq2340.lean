module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem matrix_eq_lem_2340 {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (abelianHeightsDef_192 τ).lattice, α * ω ∈ (abelianHeightsDef_192 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : CoreArithmeticNs3616 X τ τ) : ∃ n : ℤ, X = n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨-, hc⟩ := hX
  set α : ℂ := (X 1 0 : ℂ) * τ + X 1 1 with hα
  have h_mem_hyp_2744 : α ∈ (abelianHeightsDef_192 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 1 1, X 1 0, by simp [abelianHeightsDef_192, hα]; ring⟩
  have h_mem_hyp_668 : α * (τ : ℂ) ∈ (abelianHeightsDef_192 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 0 1, X 0 0, by simp [abelianHeightsDef_192, ← hc]; ring⟩
  obtain ⟨n, hn⟩ := hτ α fun ω hω => by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hω
    have e : α * ((a : ℂ) * (abelianHeightsDef_192 τ).ω₁ + b * (abelianHeightsDef_192 τ).ω₂) =
        a • α + b • (α * (τ : ℂ)) := by simp [abelianHeightsDef_192]; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h_mem_hyp_2744) (Submodule.smul_mem _ _ h_mem_hyp_668)
  have h_step_hyp_48100 : X 1 0 = 0 := by
    have := congrArg Complex.im hn
    simp [hα] at this
    exact this.resolve_right τ.im_pos.ne'
  have h_step_hyp_13094 : X 1 1 = n := by
    have := congrArg Complex.re hn
    simp [hα, h_step_hyp_48100] at this
    exact_mod_cast this
  rw [hn] at hc
  have h_step_hyp_49946 : X 0 0 = n := by
    have := congrArg Complex.im hc
    simp at this
    exact this.resolve_right τ.im_pos.ne'
  have matrix_linear_le_lem_662 : X 0 1 = 0 := by
    have := congrArg Complex.re hc
    simp [h_step_hyp_49946] at this
    exact_mod_cast this
  refine ⟨n, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094]

end Corollaries
