module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem matrix_eq_of_complex_lem_19 {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (aux_sym_2315 τ).lattice, α * ω ∈ (aux_sym_2315 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : aux_sym_9908 X τ τ) : ∃ n : ℤ, X = n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨-, hc⟩ := hX
  set α : ℂ := (X 1 0 : ℂ) * τ + X 1 1 with hα
  have h_step_35617 : α ∈ (aux_sym_2315 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 1 1, X 1 0, by simp [aux_sym_2315, hα]; ring⟩
  have h_step_8116 : α * (τ : ℂ) ∈ (aux_sym_2315 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 0 1, X 0 0, by simp [aux_sym_2315, ← hc]; ring⟩
  obtain ⟨n, hn⟩ := hτ α fun ω hω => by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hω
    have e : α * ((a : ℂ) * (aux_sym_2315 τ).ω₁ + b * (aux_sym_2315 τ).ω₂) =
        a • α + b • (α * (τ : ℂ)) := by simp [aux_sym_2315]; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h_step_35617) (Submodule.smul_mem _ _ h_step_8116)
  have h_step_42554 : X 1 0 = 0 := by
    have := congrArg Complex.im hn
    simp [hα] at this
    exact this.resolve_right τ.im_pos.ne'
  have h_step_11541 : X 1 1 = n := by
    have := congrArg Complex.re hn
    simp [hα, h_step_42554] at this
    exact_mod_cast this
  rw [hn] at hc
  have h_step_44196 : X 0 0 = n := by
    have := congrArg Complex.im hc
    simp at this
    exact this.resolve_right τ.im_pos.ne'
  have aux_sym_3145 : X 0 1 = 0 := by
    have := congrArg Complex.re hc
    simp [h_step_44196] at this
    exact_mod_cast this
  refine ⟨n, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_44196, aux_sym_3145, h_step_42554, h_step_11541]

end AuxNs3019
