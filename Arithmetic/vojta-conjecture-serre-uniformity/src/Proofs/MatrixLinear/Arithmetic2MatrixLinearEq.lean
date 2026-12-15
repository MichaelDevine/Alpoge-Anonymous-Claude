module
public import Proofs.WittSubspace.Arithmetic2WittPrime26

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
namespace MatrixLinearNs1026
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_eq_lem_11998 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => τ l + δ) a = deg_ne_lem p τ a + δ * deg_ne_lem p 1 a := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end MatrixLinearNs1026

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 in
theorem submodule_eq_lem_156 : IsPrimeLePred10 := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [supp_iff_lem_50] at h1 h2 ⊢
  intro a ha
  have e1 : deg_ne_lem p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : deg_ne_lem p τ a ≤ γ := h2 a ha
  rw [MatrixLinearNs1026.matrix_linear_eq_lem_11998]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end Arithmetic2
