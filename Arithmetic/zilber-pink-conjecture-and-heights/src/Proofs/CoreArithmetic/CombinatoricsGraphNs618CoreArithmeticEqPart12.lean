module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart6
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardSumLePart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart18
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixEq2776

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

theorem core_arithmetic_eq_of_prime_lem_32 (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) :
    (∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] [DecidableEq κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ),
      core_arithmetic_eq_lem_16174.primeDef_242 ω ι ((core_arithmetic_eq_lem_16174.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ)
      (S' : core_arithmetic_eq_lem_16174.W.M.Sub κ'), core_arithmetic_eq_lem_16174.primeDef_242 ω ι (S.convex_measure_eq_lem_4092 S') = (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S).convex_measure_eq_lem_4092 (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : core_arithmetic_eq_lem_16174.W.M.Sub κ), (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S).map (t.map ι) ≤ core_arithmetic_eq_lem_16174.primeDef_242 ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, core_arithmetic_eq_lem_16174.primeDef_242 ω ι (core_arithmetic_eq_lem_16174.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact core_arithmetic_eq_lem_16174.core_arithmetic_eq_lem_22612 ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_14108 ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact core_arithmetic_eq_lem_16174.witt_subspace_le_of_matrix_lem_40 ω ι hb t S
  · intro U
    exact core_arithmetic_eq_lem_16174.core_arithmetic_eq_lem_18090 ω ι U

end WittSubspaceNs622

end AnalyticZeroFree.Field
