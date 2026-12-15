module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTaggedCoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace CoreArithmeticNs3934
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem card_sum_le_lem_84 (V : M.Sub Unit) (v : Unit → K) : V.suppSumDef v ≤ V := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem core_arithmetic_le_lem_1258 (V : M.Sub Unit) {v : Unit → K} (core_arithmetic_eq_lem_15176 : v () ≠ 0) : V ≤ V.suppSumDef v := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ core_arithmetic_eq_lem_15176, one_smul]

end CoreArithmeticNs3934

theorem core_arithmetic_exists_lem_750 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P)

theorem core_arithmetic_eq_lem_18090 (U : A.M.Sub Unit) : core_arithmetic_eq_lem_16174.primeDef_242 ω ι (core_arithmetic_eq_lem_16174.ext Unit U) = A.red P U := by
  unfold WittSubspaceNs622.primeDef_242
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, MatrixLinearNs110.matrix_linear_eq_of_prime_lem_100, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_594]
  obtain ⟨j, hj⟩ := core_arithmetic_exists_lem_750 ω ι
  apply le_antisymm
  · exact iSup_le fun d => CoreArithmeticNs3934.card_sum_le_lem_84 _ _
  · refine (CoreArithmeticNs3934.core_arithmetic_le_lem_1258 _ (v := fun k => matrixDef_320 ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [matrixDef_320] using hj

end WittSubspaceNs622

end AnalyticZeroFree.Field
