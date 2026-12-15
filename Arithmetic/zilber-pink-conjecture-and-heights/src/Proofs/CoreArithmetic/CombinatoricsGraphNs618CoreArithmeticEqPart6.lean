module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P)

theorem core_arithmetic_eq_lem_22612 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    core_arithmetic_eq_lem_16174.primeDef_242 ω ι ((core_arithmetic_eq_lem_16174.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S) := by
  simp only [WittSubspaceNs622.primeDef_242]
  rw [core_arithmetic_eq_lem_16174.complex_analytic_mem_lem_154, A.convex_measure_eq_zero_lem_36, ((A.res P).act.hom g).core_arithmetic_eq_lem_4674]

end WittSubspaceNs622

end AnalyticZeroFree.Field
