module
public import Proofs.CoreArithmetic.CoreArithmeticNs3664LinearRecurrenceEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3664CoeffSumMem
public import Proofs.CoreArithmetic.CoreArithmeticNs3664MvpolyPolySupp
public import Proofs.CoreArithmetic.CoreArithmeticNs3664CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3664SumLePred42
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3664CombinatoricsGraphExists

@[expose] public section

namespace Corollaries.CoreArithmeticNs3664

open AbcStatement

private theorem abs_le_lem_1798 {ε : ℝ} {K : ℕ} (hK : NaturalInequalityAt ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hK 1 1 2 one_pos one_pos (by simp) rfl
    norm_num at this
  · exact_mod_cast h

theorem core_arithmetic_prop_lem_1948 {K : ℕ} (hK : NaturalInequalityAt (1 / (((23 : ℕ) : ℝ) + 1)) K) :
    IsPrimeCardNePred (84 + 24 * Nat.log 2 K) :=
  abs_eq_lem_592 K
    (core_arithmetic_prop_lem_2456 (by positivity) (abs_le_lem_1798 hK) hK)

theorem core_arithmetic_prop_lem_106 (hG : IsCoreArithmeticLePred456) {e K : ℕ}
    (hK : NaturalInequalityAt (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K) :
    IsPolyCoeffNatDegLePred (e + 2) (coreArithmeticDef_1060 K (e + 2)) :=
  core_arithmetic_eq_lem_7204 hG coeff_ne_zero_lem_28 core_arithmetic_eq_lem_5702 e K
    (core_arithmetic_prop_lem_3228 (by positivity) hK)

theorem core_arithmetic_prop_lem_1612 (hτ : IsCardLePred68) {K : ℕ}
    (hK : NaturalInequalityAt (1 / (((1 : ℕ) : ℝ) + 1)) K) : IsPrimeExistsPred104 (coreArithmeticDef_682 K) :=
  combinatorics_graph_eq_lem_884 hτ K (core_arithmetic_lt_lem_338 (by positivity) hK)

theorem core_arithmetic_prop_lem_1516 (hG : IsCoreArithmeticLePred456) (h_eq_hyp_2486 : IsCoreArithmeticEqPred322)
    (hτ : IsCardLePred68) {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsCoreArithmeticEqPred1924 K :=
  core_arithmetic_prop_lem_1838 hG coeff_ne_zero_lem_28 core_arithmetic_eq_lem_5702
    core_arithmetic_eq_lem_7204 abs_eq_lem_592 h_eq_hyp_2486 hτ
    combinatorics_graph_eq_lem_884 hK

end Corollaries.CoreArithmeticNs3664
