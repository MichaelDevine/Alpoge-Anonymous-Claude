module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem eq_of_weierstrass_complex_lem_6 {W : WeierstrassCurve ℂ}
    (hW : ∀ L : PeriodPair, weierstrassComplexDef_10 W L → ∀ α : ℂ,
      (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n)
    (Λ : PeriodPair) (hΛ : weierstrassComplexDef_10 W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (α : ℂ)
    (hα : ∀ ω ∈ (aux_sym_2315 τ).lattice, α * ω ∈ (aux_sym_2315 τ).lattice) : ∃ n : ℤ, α = n := by
  have h2 : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have ht : (τ : ℂ) * Λ.ω₂ = Λ.ω₁ := by rw [hτ, div_mul_cancel₀ _ h2]
  refine hW Λ hΛ α fun ω hω => ?_
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hω
  have hmem : (n : ℂ) + m * (τ : ℂ) ∈ (aux_sym_2315 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨n, m, by simp [aux_sym_2315]⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 (hα _ hmem)
  simp only [aux_sym_2315, mul_one] at hab
  exact PeriodPair.mem_lattice.2 ⟨b, a, by linear_combination Λ.ω₂ * hab + (α * m - b) * ht⟩

end AuxNs3019
