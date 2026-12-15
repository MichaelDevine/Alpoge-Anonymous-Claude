module
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236

@[expose] public section

namespace Corollaries

theorem artin_galois_mem_of_ideal_lem_2 {K : Type} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) {z : ℂ}
    (hz : IsAlgebraic ℚ z) : z ∈ ι.range := by
  have : CharZero K := ι.charZero
  have hp : minpoly ℚ z ≠ 0 := minpoly.ne_zero hz.isIntegral
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (((minpoly ℚ z).map (algebraMap ℚ K)).map ι).IsRoot z := by
    rw [Polynomial.map_map, Subsingleton.elim (ι.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ),
      Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  exact (IsAlgClosed.splits _).mem_range_of_isRoot
    (Polynomial.map_ne_zero hp) witt_subspace_prop_of_mvpoly_poly_lem_138

end Corollaries
