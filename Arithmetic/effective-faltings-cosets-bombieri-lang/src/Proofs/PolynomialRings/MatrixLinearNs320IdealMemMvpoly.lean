module

public import Proofs.MatrixLinear.MatrixLinearNs320MatrixLinearNs2472
import Proofs.PolynomialRings.MatrixLinearNs326PolynomialRingsExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial

namespace PolynomialRingsNs2112

theorem ideal_mem_of_mvpoly_poly_lem_24 {K : Type} [Field K] {q : ℕ} {α : Type} (ω : α → MvPolynomial (Fin q) K)
    (h : ∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) (j : Fin q) :
    X j ∈ (Ideal.span (Set.range ω)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro t ht
  have matrix_linear_exists_lem_1318 : t = 0 := h t fun a => ht _ (Ideal.subset_span ⟨a, rfl⟩)
  simp [matrix_linear_exists_lem_1318]

theorem matrix_linear_mem_of_abs_lem_6 {K : Type} [Field K] {q : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (h : ∀ j, X j ∈ J.radical) : ∃ k : ℕ, ∀ j, X j ^ k ∈ J := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun j => J.pow_mem_of_pow_mem (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_144 {K : Type} [Field K] (g : MvPolynomial (Fin 0) K) (hg : g.IsHomogeneous 1) :
    g = 0 := by
  ext μ
  refine (hg.coeff_eq_zero ?_).trans (by simp)
  rw [Subsingleton.elim μ 0]
  simp

end PolynomialRingsNs2112

theorem idealDef_268 : PolynomialRingsNs2112 := by
  intro K _ q m α _ ω _ h
  obtain ⟨k, hk⟩ := PolynomialRingsNs2112.matrix_linear_mem_of_abs_lem_6 _ (PolynomialRingsNs2112.ideal_mem_of_mvpoly_poly_lem_24 ω h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, fun g hg => by rw [PolynomialRingsNs2112.polynomial_rings_eq_zero_of_mvpoly_poly_lem_144 g hg]; exact zero_mem _⟩
  · exact ⟨q * k, AmpleCotangent.MatrixLinearNs326.deg_eq_lem_44 K q k _ hq hk⟩

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
