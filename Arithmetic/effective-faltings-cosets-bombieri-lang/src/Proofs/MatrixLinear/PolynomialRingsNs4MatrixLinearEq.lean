import Proofs.AbelianHeights.PolynomialRingsNs4PolynomialRingsLe

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4

open MvPolynomial

namespace MatrixLinearNs146

theorem matrix_linear_eq_of_mvpoly_poly_lem_562 {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {m E : ℕ}
    (hf : f.IsHomogeneous m) (h_step_hyp_43500 : m ≤ E) (h : MvPolynomial σ R) :
    homogeneousComponent E (h * f) = homogeneousComponent (E - m) h * f := by
  have key : ∀ j, homogeneousComponent E (homogeneousComponent j h * f) =
      if j = E - m then homogeneousComponent j h * f else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j h).mul hf))]
    split_ifs <;> first | rfl | omega
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, map_sum]
  simp_rw [key, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at hmem
    omega

theorem matrix_linear_mem_of_mvpoly_poly_lem_44 {R : Type*} [CommSemiring R] {q D : ℕ} {h : MvPolynomial (Fin q) R}
    {μ : Fin q →₀ ℕ} (hμ : μ ∈ (homogeneousComponent D h).support) : μ ∈ IsPolynomialRingsLePred30 q D := by
  rw [mem_support_iff, coeff_homogeneousComponent] at hμ
  have IsPolyCoeffNatDegLePred6 : μ.degree = D := by
    by_contra coeff_ne_zero_of_val_lem
    simp [coeff_ne_zero_of_val_lem] at hμ
  simp only [IsPolynomialRingsLePred30, Finset.mem_map, Equiv.coe_toEmbedding, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨μ, by rw [← Finsupp.degree_eq_sum]; exact IsPolyCoeffNatDegLePred6, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem witt_subspace_mem_of_mvpoly_poly_lem_8 {F ι : Type*} [Field F] {q : ℕ} (D : ℕ) (f : ι → MvPolynomial (Fin q) F)
    (h : MvPolynomial (Fin q) F) (a : ι) :
    homogeneousComponent D h * f a ∈
      Submodule.span F (Set.range fun p : IsPolynomialRingsLePred30 q D × ι => monomial p.1.1 1 * f p.2) := by
  rw [as_sum (homogeneousComponent D h), Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have supp_deg_mem_lem : monomial μ ((homogeneousComponent D h).coeff μ) * f a =
      (homogeneousComponent D h).coeff μ • (monomial μ 1 * f a) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [supp_deg_mem_lem]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨μ, matrix_linear_mem_of_mvpoly_poly_lem_44 hμ⟩, a), rfl⟩)

theorem abelian_heights_le_lem_52 {q : ℕ} (m : ℕ) (hq : 0 < q) : m ≤ IsFinrankNeZeroPred q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  unfold IsFinrankNeZeroPred
  omega

end MatrixLinearNs146

open MatrixLinearNs146 in
theorem matrix_linear_eq_lem_10388 : MatrixLinearNs146 := by
  intro hN q m ι F _ _ _ f hq hf witt_subspace_eq_zero_lem_174 g hg
  have : Infinite F := CharZero.infinite F
  obtain ⟨h, hsum⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN q m ι F f hf witt_subspace_eq_zero_lem_174 g hg)
  have h_le_hyp_1368 : g = homogeneousComponent (IsFinrankNeZeroPred q m) g := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hg)]
    simp
  rw [h_le_hyp_1368, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [matrix_linear_eq_of_mvpoly_poly_lem_562 (hf a) (abelian_heights_le_lem_52 m hq)]
  exact witt_subspace_mem_of_mvpoly_poly_lem_8 _ f (h a) a

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4
