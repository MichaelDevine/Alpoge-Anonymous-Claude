import Proofs.Scheme.SchemeRingHomSubgroupDefs

namespace AuxNs1944.AuxStruct92

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : AuxStruct297}

theorem aux_sym_4179 (M : AuxStruct297) [NumberField M] :
    ∃ S : Finset aux_sym_4014, ∀ g : RingAut aux_sym_4014, (∀ a ∈ S, g a = a) → g ∈ AuxNs181 M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : aux_sym_4014), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : aux_sym_4014) * (b i : aux_sym_4014) := by
    have := congrArg (algebraMap M aux_sym_4014) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end AuxNs1944.AuxStruct92
