import Proofs.CombinatoricsGraph.WittSubspaceFieldNsCoreArithmeticEq
import Proofs.CoreArithmetic.WittSubspaceFieldNsSumProdEq
import Proofs.CombinatoricsGraph.WittSubspaceFieldNsSuppLePred2
import Proofs.WittSubspace.WittSubspaceFieldNsGradingPolyWeightedHomog
import Proofs.WittSubspace.WittSubspaceFieldNsWittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs696SumMem1242

namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open WittSubspaceFieldNs _root_.NumberField Module

theorem inf_place_fin_place_exp_ne_zero_lem_2 : IsCoreArithmeticEqPred2886 :=
  combinatorics_graph_eq_lem_1440 (witt_subspace_eq_lem_532 (combinatorics_graph_lt_lem_132 core_arithmetic_lt_lem_464))
      (witt_subspace_lt_lem_174 witt_teichmuller_coeff_eq_zero_lem_12)

theorem witt_subspace_prop_of_inf_place_fin_place_lem_14 (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin r → Fin R)
    (IsArtinGaloisExistsPred252 : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := inf_place_fin_place_exp_ne_zero_lem_2 r R _ n hr K rfl L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF x hx
    (by
      rw [Real.rpow_def_of_pos (log_height_eq_lem_8.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [affineHeight]
      field_simp)
    (by
      rw [complexAnalyticDef_2, finPlaceIdealNormIdealDef_4, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end ExplicitBounds.WittSubspaceNs696
