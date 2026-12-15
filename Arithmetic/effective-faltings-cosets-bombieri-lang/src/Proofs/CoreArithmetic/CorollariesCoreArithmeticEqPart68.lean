module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_eq_lem_16188 : IsPolynomialRingsEqPred370 := by
  intro h_integral_hyp_2
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← h_integral_hyp_2]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [h_integral_hyp_2]
    exact hK a b c ha hb hc hab

end Corollaries
