import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.CombinatoricsGraph.ArtinGaloisNs368IdealPrimeStruct50
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs430.W
open UniformPoints2.W (AbelianHeightsNs314 E)
theorem core_arithmetic_eq_lem_7498 {b c : ℕ → ℕ} {p q σ : ℕ} (IsCoreArithmeticLtPred24 : b σ ≤ E p σ) (cc : ∀ s, c s ≤ E q s) : AbelianHeightsNs314 7 (q + (p + 1 + 1) + 1 + 1 + 1) σ (b σ * (c (b σ + σ + 1) + 1) ^ σ) :=
  AbelianHeightsNs314.mul (AbelianHeightsNs314.mono IsCoreArithmeticLtPred24 (by omega)) (AbelianHeightsNs314.pow (AbelianHeightsNs314.computable_eq_lem_30 (AbelianHeightsNs314.matrix_linear_exists_lem_20 (cc _) (AbelianHeightsNs314.computable_eq_lem_30 (AbelianHeightsNs314.add IsCoreArithmeticLtPred24 AbelianHeightsNs314.coreArithmeticDef_56)))) AbelianHeightsNs314.coreArithmeticDef_56)
theorem convex_measure_le_lem_46 (cmp : UniformPoints2.W.IsMatrixLinearEqPred1446) (rel : UniformPoints2.W.MvpolyPolyStruct108) (core_arithmetic_eq_lem_22208 : UniformPoints2.IsPolynomialRingsExistsPred142) (sum_eq_zero_lem_174 : UniformPoints2.IsAbsSumExistsPred20) : UniformPoints2.W.IsNcardExistsPred28 := by
  obtain ⟨b, IsCoreArithmeticLtPred24, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, fun σ => AbelianHeightsNs314.mono (core_arithmetic_eq_lem_7498 (IsCoreArithmeticLtPred24 σ) cc) (by norm_num),
    fun σ k _ _ _ un N le X cut => ArtinGaloisNs368.combinatorics_graph_prop_of_mvpoly_poly_lem_36 core_arithmetic_eq_lem_22208 sum_eq_zero_lem_174 le (cmp σ k un N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end UniformPoints2.CoreArithmeticNs430.W
