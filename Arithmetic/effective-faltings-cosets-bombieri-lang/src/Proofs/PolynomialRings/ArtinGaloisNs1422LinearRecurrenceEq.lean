module
public import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial

namespace PolynomialRingsNs676

theorem linear_recurrence_eq_lem_56 {σ : Type} (μ : σ →₀ ℕ) (i : σ) (h : μ i ≠ 0) :
    μ = Finsupp.single i 1 + (μ - Finsupp.single i 1) := by
  ext j
  by_cases hj : i = j
  · subst hj
    simp
    omega
  · simp [hj]

theorem computable_eq_lem_30 {K : Type} [Field K] {q n : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (matrix_eq_zero_lem_168 : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous n → g ∈ J) (g : MvPolynomial (Fin q) K)
    (hg : g.IsHomogeneous (n + 1)) : g ∈ J := by
  rw [g.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have IsPolyCoeffNatDegLePred6 : μ.degree = n + 1 := by
    have := hg (mem_support_iff.mp hμ)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at IsPolyCoeffNatDegLePred6
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by simpa using Finsupp.ne_iff.mp hμ0
  have hsplit := linear_recurrence_eq_lem_56 μ i hi
  have h_prod_mem_hyp_4 : (μ - Finsupp.single i 1).degree = n := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hmono : monomial μ (g.coeff μ) = X i * monomial (μ - Finsupp.single i 1) (g.coeff μ) := by
    rw [X, monomial_mul_monomial, one_mul, ← hsplit]
  rw [hmono]
  exact J.mul_mem_left _ (matrix_eq_zero_lem_168 _ (isHomogeneous_monomial _ h_prod_mem_hyp_4))

end PolynomialRingsNs676

theorem polynomial_rings_eq_lem_3756 : PolynomialRingsNs676 := by
  intro K _ q N N' J hNN' matrix_eq_zero_lem_168
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN'
  clear hNN'
  induction k with
  | zero => simpa using matrix_eq_zero_lem_168
  | succ k ih => exact PolynomialRingsNs676.computable_eq_lem_30 J ih

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
