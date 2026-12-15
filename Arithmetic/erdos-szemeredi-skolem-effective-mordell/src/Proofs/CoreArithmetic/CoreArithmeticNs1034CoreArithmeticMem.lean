import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602

namespace ArtinGaloisNs790.CoreArithmeticNs1034

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : AlgClosureLoc10}

theorem core_arithmetic_mem_lem_502 (M : AlgClosureLoc10) [NumberField M] :
    ∃ S : Finset AlgebraicNumbers, ∀ g : RingAut AlgebraicNumbers, (∀ a ∈ S, g a = a) → g ∈ CoreArithmeticNs92 M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : AlgebraicNumbers), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : AlgebraicNumbers) * (b i : AlgebraicNumbers) := by
    have := congrArg (algebraMap M AlgebraicNumbers) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end ArtinGaloisNs790.CoreArithmeticNs1034
