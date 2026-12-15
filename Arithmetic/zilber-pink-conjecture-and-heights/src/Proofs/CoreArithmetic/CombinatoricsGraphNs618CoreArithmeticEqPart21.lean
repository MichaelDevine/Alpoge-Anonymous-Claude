module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs3022

theorem core_arithmetic_eq_lem_21810 {L : Type} [Field L] [NumberField L] (a : 𝓞 L) :
    ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) := by
  obtain ⟨y, hy⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 L) a
  rw [Algebra.intNorm_eq_norm] at hy
  refine ⟨y, ?_⟩
  rw [← hy, eq_intCast]

end AnalyticZeroFree.Field.CoreArithmeticNs3022
