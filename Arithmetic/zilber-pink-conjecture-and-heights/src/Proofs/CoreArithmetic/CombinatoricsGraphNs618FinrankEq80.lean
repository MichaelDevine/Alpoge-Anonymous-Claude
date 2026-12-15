module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618CardNeZero
public import Proofs.MatrixLinear.CombinatoricsGraphNs618PiMatrixLinearEq
public import Proofs.WittSubspace.CombinatoricsGraphNs618PadicEqPrime
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

theorem finrank_eq_lem_80 (IsPolyCoeffNatDegLePred6 : ∀ A : MatrixLinearNs110, Nonempty (ConvexMeasureNs62 A)) : GaloisFinrankStruct4 := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨core_arithmetic_eq_lem_16174⟩ := WittSubspaceNs622.schemes_curves_nonempty_of_mvpoly_poly_lem L b A
  obtain ⟨deg⟩ := IsPolyCoeffNatDegLePred6 A
  refine ⟨b, hb, core_arithmetic_eq_lem_16174, fun S hS => core_arithmetic_eq_lem_16174.finrank_prop_lem_20 S hS, fun U hU => core_arithmetic_eq_lem_16174.combinatorics_graph_prop_lem_1656 U hU,
    fun S ε hε => core_arithmetic_eq_lem_16174.artin_galois_exists_lem_8 S ε hε, fun ℓ _ _ _ S a ha => core_arithmetic_eq_lem_16174.padic_val_eq_of_prime_lem_20 ω hb deg ℓ S a ha,
    fun P _ ι => core_arithmetic_eq_lem_16174.core_arithmetic_eq_of_prime_lem_32 ω hb P ι⟩

end AnalyticZeroFree.Field
