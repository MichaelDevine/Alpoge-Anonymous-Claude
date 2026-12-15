import Proofs.CoreArithmetic.AbelianHeightsNs194CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmetic2140
import Proofs.AbelianHeights.CorollariesTorsionAbelianHeightsEqPart2
import Proofs.CombinatoricsGraph.CorollariesCountCombinatoricsGraphLe

namespace Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194

open AbcStatement Corollaries Corollaries.AbelianHeightsNs352 Corollaries.CoreArithmeticNs3564 Arithmetic2.Variants.MatrixLinearNs12 NumberField Module Real

theorem abelian_heights_eq_lem_2518 : IsZmodEqPred26 :=
  core_arithmetic_prop_lem_2140 zeta_lseries_eq_lem_36 abelian_heights_eq_lem_3014 abelian_heights_eq_lem_1932 core_arithmetic_eq_lem_24286
    matrix_linear_eq_lem_7662 combinatorics_graph_ne_lem_66

theorem core_arithmetic_eq_lem_3388 : DiscrPrimeStruct6 :=
  prime_eq_lem_284 core_arithmetic_eq_lem_16126 core_arithmetic_eq_lem_18044 matrix_linear_eq_lem_13250 core_arithmetic_eq_lem_14074

theorem abelian_heights_eq_lem_422 (d : ℕ) : ArtinGaloisNs1958 d (1 / 50) (abelianHeightsDef_384 d 49) := by
  have h := core_arithmetic_eq_lem_4646 d 49
  norm_num at h ⊢
  exact h

theorem discr_abs_le_of_finrank_prime_lem_2 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (hΔ : W.Δ ≠ 0) (h_step_hyp_39844 : IsAbelianHeightsExistsPred52 W) (hp : p.Prime) (hN : IsAbelianHeightsExistsPred46 W p) (c γ d : ℕ) (A : ℝ)
    (hγ : γ = 120) (hc : c = 10 ^ 700) (hd : finrank ℚ F = d)
    (hA : A = abelianHeightsDef_384 d 49) :
    (p : ℝ) ≤ abelianHeightsDef_344 + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ :=
  core_arithmetic_eq_lem_24226.2.2 c γ d A (hc ▸ hγ ▸ abelian_heights_eq_lem_2518.2) (hA ▸ abelian_heights_eq_lem_422 d) F hd W p hΔ h_step_hyp_39844 hp hN

end Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194
