import Proofs.WittSubspace.WittSubspaceNs138DefsPrime202
import Proofs.CoreArithmetic.WittSubspaceDegreeNs4ProdEqSum
import Proofs.WittSubspace.WittSubspaceDegreeNs4WittEq98

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

theorem core_arithmetic_eq_of_prime_lem_68 (p : ℕ) [Fact p.Prime] : IsWittSubspaceExistsPred136 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := WittSubspaceDegreeNs4.core_arithmetic_lt_lem_612
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_diff_hyp, h_eq_hyp_2662⟩ := WittSubspaceDegreeNs4.core_arithmetic_prop_lem_738 p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, h_diff_hyp, h_eq_hyp_2662, fun i y =>
    ⟨WittSubspaceDegreeNs4.core_arithmetic_prop_lem_2570 p s l hx i y,
      WittSubspaceDegreeNs4.core_arithmetic_prop_lem_1500 p s l hl hx1 hx i y⟩⟩

theorem core_arithmetic_prop_of_prime_lem_44 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    IsSubmoduleCoeffMemPred p K :=
  WittSubspaceDegreeNs4.submodule_coeff_mem_of_prime_lem p K

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
