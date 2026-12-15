import Proofs.AbelianHeights.PolynomialRingsNs4PolynomialRingsLe
import Proofs.WittSubspace.Bounded2IntegerAbsLe2418

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4

open NumberField Height MvPolynomial Module

namespace AbelianHeightsNs326

theorem deg_eq_lem_52 {q D : ℕ} {μ : Fin q →₀ ℕ} (h : μ ∈ IsPolynomialRingsLePred30 q D) : μ.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.Nat.mem_antidiagonalTuple.mp ht

theorem supp_coeff_abs_le_lem_8 {σ : Type*} (μ : σ →₀ ℕ) :
    ∑ s ∈ (monomial μ (1 : ℤ)).support, |((monomial μ (1 : ℤ)).coeff s : ℝ)| ≤ 1 := by
  classical
  simp [support_monomial]

theorem abelian_heights_eq_lem_2332 (F : Type) [Field F] [NumberField F] (q D : ℕ) :
    max (mulHeightBound fun μ : IsPolynomialRingsLePred30 q D => monomial μ.1 (1 : F)) 1 = 1 := by
  refine le_antisymm ?_ (le_max_right _ _)
  have h := Arithmetic2.V.Bounded2.finrank_le_of_mvpoly_poly_lem_10 (F := F)
    (fun μ : IsPolynomialRingsLePred30 q D => monomial μ.1 (1 : ℤ)) le_rfl fun μ => supp_coeff_abs_le_lem_8 μ.1
  simpa [map_monomial] using h

end AbelianHeightsNs326

theorem abelian_heights_eq_lem_616 : AbelianHeightsNs326 := by
  intro F _ _ q D x
  have hhom : ∀ μ : IsPolynomialRingsLePred30 q D, (monomial μ.1 (1 : F)).IsHomogeneous D :=
    fun μ => isHomogeneous_monomial _ (AbelianHeightsNs326.deg_eq_lem_52 μ.2)
  have key := logHeight_eval_le hhom x
  rw [AbelianHeightsNs326.abelian_heights_eq_lem_2332, Real.log_one, zero_add] at key
  exact key

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4
