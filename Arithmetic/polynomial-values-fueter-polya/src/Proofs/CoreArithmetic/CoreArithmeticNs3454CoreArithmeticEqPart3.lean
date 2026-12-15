module
public import Proofs.ArtinGalois.CoreArithmeticNs3454FinrankNcardStruct2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs3454

theorem core_arithmetic_eq_lem_5716 : ArtinGaloisStruct176 := by
  intro F K _ _ _ _ O O' hO h_eq_hyp_4800 hle
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨c, hc⟩ := h_eq_hyp_4800.2 x hx
  have hnon : x - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : x - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

end Arithmetic2.CoreArithmeticNs3454
