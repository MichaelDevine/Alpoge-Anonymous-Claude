module
public import Proofs.MvPolynomial.MvpolyPolyMatrix120

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs3220

open MvPolynomial

namespace AuxNs2123

theorem aux_eq_lem_1145 {σ : Type} (μ : σ →₀ ℕ) (i : σ) (h : μ i ≠ 0) :
    μ = Finsupp.single i 1 + (μ - Finsupp.single i 1) := by
  ext j
  by_cases hj : i = j
  · subst hj
    simp
    omega
  · simp [hj]

theorem aux_decl_289 {K : Type} [Field K] {q n : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (aux_sym_5952 : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous n → g ∈ J) (g : MvPolynomial (Fin q) K)
    (hg : g.IsHomogeneous (n + 1)) : g ∈ J := by
  rw [g.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have aux_sym_8921 : μ.degree = n + 1 := by
    have := hg (mem_support_iff.mp hμ)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at aux_sym_8921
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by simpa using Finsupp.ne_iff.mp hμ0
  have hsplit := aux_eq_lem_1145 μ i hi
  have h_step_12352 : (μ - Finsupp.single i 1).degree = n := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hmono : monomial μ (g.coeff μ) = X i * monomial (μ - Finsupp.single i 1) (g.coeff μ) := by
    rw [X, monomial_mul_monomial, one_mul, ← hsplit]
  rw [hmono]
  exact J.mul_mem_left _ (aux_sym_5952 _ (isHomogeneous_monomial _ h_step_12352))

end AuxNs2123

theorem aux_lem_16973 : AuxNs2123 := by
  intro K _ q N N' J hNN' aux_sym_5952
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN'
  clear hNN'
  induction k with
  | zero => simpa using aux_sym_5952
  | succ k ih => exact AuxNs2123.aux_decl_289 J ih

end aux_sym_5167.AuxNs409.AuxNs3220
