module
public import Proofs.CoreArithmetic.CorollariesInfPlaceSqrt
public import Proofs.ArtinGalois.ArtinGalois454

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_14704 : IdealNormIdealDiscrStruct := by
  intro K _ _ S S₀ hS h_eq_hyp_2056 hsum
  obtain ⟨_, _, _, l, hl, h_mem_hyp_2646, _, hlb, q, hq, hlq, hnorm, _⟩ :=
    ideal_norm_ideal_mem_of_discr_finrank_lem (K := K) hS h_eq_hyp_2056 hsum
  exact ⟨l, hl, h_mem_hyp_2646, hlb, q, hq, hlq, hnorm⟩

end Corollaries
