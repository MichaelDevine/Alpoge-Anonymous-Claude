module
public import Proofs.MvPolynomial.MvpolyMatrixDet161

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

theorem aux_le_lem_304 {n k : ℕ} (hn : 0 < n) (μ : Fin n →₀ ℕ) (hμ : μ.degree = n * k) :
    ∃ j, k ≤ μ j := by
  by_contra h
  push Not at h
  have aux_sym_8036 : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ j, μ j < ∑ _j : Fin n, k := Finset.sum_lt_sum_of_nonempty aux_sym_8036 fun j _ => h j
  rw [← Finsupp.degree_eq_sum, hμ] at hlt
  simp at hlt

theorem mem_of_mvpoly_ideal_lem_26 {K : Type} [Field K] {n k : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (aux_sym_5952 : ∀ j, X j ^ k ∈ J) (μ : Fin n →₀ ℕ) (c : K) {j : Fin n} (hj : k ≤ μ j) : monomial μ c ∈ J := by
  have hle : Finsupp.single j k ≤ μ := Finsupp.single_le_iff.mpr hj
  have hμ : monomial μ c = X j ^ k * monomial (μ - Finsupp.single j k) c := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [hμ]
  exact J.mul_mem_right _ (aux_sym_5952 j)

theorem aux_lem_13667 : mvpolyIdealDef_14 := by
  intro K _ n k J hn aux_sym_5952 q hq
  rw [q.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have hd : μ.degree = n * k := by
    have := hq (mem_support_iff.mp hμ)
    rwa [Finsupp.degree_eq_weight_one]
  obtain ⟨j, hj⟩ := aux_le_lem_304 hn μ hd
  exact mem_of_mvpoly_ideal_lem_26 J aux_sym_5952 μ _ hj

end aux_sym_5167.AuxNs3151.AuxNs963
