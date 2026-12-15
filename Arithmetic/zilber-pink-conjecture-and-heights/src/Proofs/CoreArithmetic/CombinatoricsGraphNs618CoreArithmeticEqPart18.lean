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


namespace CoreArithmeticNs1592

theorem core_arithmetic_eq_of_matrix_prime_lem_4 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    matrixDef_320 ω ι κ' * matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixDef_8 ω t) = t.map ι * matrixDef_320 ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : PrimeZmodPrimeStruct P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, matrixDef_320, matrixMatrixDef_262, Matrix.map_apply, matrixDef_8, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end CoreArithmeticNs1592

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P)

theorem witt_subspace_le_of_matrix_lem_40 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S).map (t.map ι) ≤ core_arithmetic_eq_lem_16174.primeDef_242 ω ι (S.map (toF t)) := by
  have h_step_hyp_26672 := (A.convex_measure_le_of_matrix_lem_34 P (matrixDef_8 ω t) (core_arithmetic_eq_lem_16174.e κ S)).1
  have hF : matrixDef_8 b (toF t) = matrixMatrixDef_262 ℚ (matrixDef_8 ω t) := sum_eq_of_matrix_lem_196 ω b hb t
  unfold WittSubspaceNs622.primeDef_242
  rw [core_arithmetic_eq_lem_16174.e_map, hF, CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs1592.core_arithmetic_eq_of_matrix_prime_lem_4, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_step_hyp_26672

end WittSubspaceNs622

end AnalyticZeroFree.Field
