module

public import Proofs.NumberField.NumberFieldMvpolyMatrix105
import Proofs.MvPolynomial.MvpolyIdealFinsetLe3

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial

namespace AuxNs6257

theorem ideal_mem_of_mvpoly_aeval_lem_2 {K : Type} [Field K] {q : ℕ} {α : Type} (ω : α → MvPolynomial (Fin q) K)
    (h : ∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) (j : Fin q) :
    X j ∈ (Ideal.span (Set.range ω)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro t ht
  have aux_sym_9449 : t = 0 := h t fun a => ht _ (Ideal.subset_span ⟨a, rfl⟩)
  simp [aux_sym_9449]

theorem aux_mem_lem_1673 {K : Type} [Field K] {q : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (h : ∀ j, X j ∈ J.radical) : ∃ k : ℕ, ∀ j, X j ^ k ∈ J := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun j => J.pow_mem_of_pow_mem (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem eq_zero_of_mvpoly_lem_26 {K : Type} [Field K] (g : MvPolynomial (Fin 0) K) (hg : g.IsHomogeneous 1) :
    g = 0 := by
  ext μ
  refine (hg.coeff_eq_zero ?_).trans (by simp)
  rw [Subsingleton.elim μ 0]
  simp

end AuxNs6257

theorem aux_decl_927 : AuxNs6257 := by
  intro K _ q m α _ ω _ h
  obtain ⟨k, hk⟩ := AuxNs6257.aux_mem_lem_1673 _ (AuxNs6257.ideal_mem_of_mvpoly_aeval_lem_2 ω h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, fun g hg => by rw [AuxNs6257.eq_zero_of_mvpoly_lem_26 g hg]; exact zero_mem _⟩
  · exact ⟨q * k, AuxNs3151.AuxNs963.aux_lem_13667 K q k _ hq hk⟩

end aux_sym_5167.AuxNs409.AuxNs952
