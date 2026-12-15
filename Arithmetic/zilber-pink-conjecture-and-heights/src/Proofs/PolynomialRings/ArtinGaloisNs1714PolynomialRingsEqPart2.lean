import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.CombinatoricsGraph.ArtinGaloisNs42CoeffEq530

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

theorem polynomial_rings_eq_lem_6718 : IsMvpolyPolyIffPred12 := by
  obtain ⟨κ, -, h⟩ := ArtinGaloisNs2896.ArtinGaloisNs42.schemes_curves_eq_lem_2302
  intro N hN
  obtain ⟨a, d, D, -, -, -, -, h5⟩ := h N hN
  refine ⟨∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
    MvPolynomial.monomial (Finsupp.single 0 p.2 + Finsupp.single 1 p.1) (a p : ℚ), ?_, fun x y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun p hp =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have linear_recurrence_eq_lem_320 : p.2 + p.1 ≤ 2 * N ^ 4 := by omega
    simpa [Fin.sum_univ_two] using linear_recurrence_eq_lem_320
  · rw [← h5, map_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun p _ => ?_)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, mul_assoc]

end ArtinGaloisNs1714
