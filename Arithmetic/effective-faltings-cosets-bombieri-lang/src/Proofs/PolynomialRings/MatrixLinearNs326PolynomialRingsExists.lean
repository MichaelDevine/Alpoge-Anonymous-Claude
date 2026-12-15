module
public import Proofs.MatrixLinear.MatrixLinearNs326MvpolyPolySubmodule

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial

theorem polynomial_rings_exists_of_deg_lem {n k : ℕ} (hn : 0 < n) (μ : Fin n →₀ ℕ) (hμ : μ.degree = n * k) :
    ∃ j, k ≤ μ j := by
  by_contra h
  push Not at h
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ j, μ j < ∑ _j : Fin n, k := Finset.sum_lt_sum_of_nonempty coeff_ne_zero_of_val_lem fun j _ => h j
  rw [← Finsupp.degree_eq_sum, hμ] at hlt
  simp at hlt

theorem polynomial_rings_mem_of_mvpoly_poly_lem_174 {K : Type} [Field K] {n k : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (matrix_eq_zero_lem_168 : ∀ j, X j ^ k ∈ J) (μ : Fin n →₀ ℕ) (c : K) {j : Fin n} (hj : k ≤ μ j) : monomial μ c ∈ J := by
  have hle : Finsupp.single j k ≤ μ := Finsupp.single_le_iff.mpr hj
  have hμ : monomial μ c = X j ^ k * monomial (μ - Finsupp.single j k) c := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [hμ]
  exact J.mul_mem_right _ (matrix_eq_zero_lem_168 j)

theorem deg_eq_lem_44 : MvpolyPolyIdealStruct36 := by
  intro K _ n k J hn matrix_eq_zero_lem_168 q hq
  rw [q.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have hd : μ.degree = n * k := by
    have := hq (mem_support_iff.mp hμ)
    rwa [Finsupp.degree_eq_weight_one]
  obtain ⟨j, hj⟩ := polynomial_rings_exists_of_deg_lem hn μ hd
  exact polynomial_rings_mem_of_mvpoly_poly_lem_174 J matrix_eq_zero_lem_168 μ _ hj

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
