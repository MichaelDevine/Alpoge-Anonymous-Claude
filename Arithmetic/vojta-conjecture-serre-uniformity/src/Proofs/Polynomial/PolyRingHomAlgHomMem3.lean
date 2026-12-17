module
public import Proofs.Weierstrass.WeierstrassRingHomComplex

@[expose] public section

namespace AuxNs3019

theorem aux_lem_1235 {K : Type} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) {z : ℂ}
    (hz : IsAlgebraic ℚ z) : z ∈ ι.range := by
  have : CharZero K := ι.charZero
  have hp : minpoly ℚ z ≠ 0 := minpoly.ne_zero hz.isIntegral
  have aux_sym_5102 : (((minpoly ℚ z).map (algebraMap ℚ K)).map ι).IsRoot z := by
    rw [Polynomial.map_map, Subsingleton.elim (ι.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ),
      Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  exact (IsAlgClosed.splits _).mem_range_of_isRoot
    (Polynomial.map_ne_zero hp) aux_sym_5102

end AuxNs3019
