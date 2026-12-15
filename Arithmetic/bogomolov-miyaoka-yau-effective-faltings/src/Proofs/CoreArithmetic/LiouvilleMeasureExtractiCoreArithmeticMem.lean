module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106
import Proofs.CombinatoricsGraph.CoreArithmeticNs3410CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs3410SumBelow
import Proofs.CoreArithmetic.CoreArithmeticNs3410RelCoreArithmetic3130

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

open CoreArithmeticNs3410 in
theorem core_arithmetic_mem_of_prime_lem_6 (I : Finset matrixDef_658) (E : Finset ℝ) (J : MatrixStruct66 matrixDef_658) (matrix_linear_le_lem_250 : IsTensorLiouvilleEqPred54 I E J)
    (hdiag : SumStruct120 I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → MatrixStruct66 matrixDef_658)
    (hq : ∀ ℓ ∈ P, TensorLiouvilleStruct6 I E (q ℓ) J ℓ ∧ IsTensorLiouvilleLePred6 I E (q ℓ) ∧ TensorLiouvilleStruct20 I E (q ℓ)) (h_eq_hyp_2502 : LogSumStruct8 I E J P q) :
    ∃ Δ : ℕ → MatrixStruct66 matrixDef_658, (∀ ℓ ∈ P, TensorLiouvilleStruct6 I E (Δ ℓ) J ℓ ∧ IsTensorLiouvilleEqPred54 I E (Δ ℓ) ∧ SumStruct120 I E (Δ ℓ)) ∧
      LogSumStruct8 I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, IsMatrixNeZeroPred10 I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have matrix_linear_eq_lem_5466 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → ConvexMeasureNs406 matrixDef_658} (hx : ∀ j, Local2 I E (x j)) (β : ρ → ℝ),
      (CoreArithmeticNs3410.IsSubmoduleIffPred (core_arithmetic_eq_lem_3492 hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        coreArithmeticDef_2460 matrix_linear_le_lem_250 hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (WittSubspaceNs1120.prod_eq_lem_8 x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨core_arithmetic_eq_lem_3492 hx β⟩, rfl, hW ▸ sum_prop_lem_102 hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (core_arithmetic_eq_lem_3492 hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := sum_le_lem_94 (B := coreArithmeticDef_2460 matrix_linear_le_lem_250 hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => coreArithmeticDef_1586 (q ℓ))
    (fun ℓ a b => a.propIndicator fun hs => b.propIndicator fun ht => by
      rw [core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_7802 (hmono ℓ), core_arithmetic_eq_lem_7802 (hmono ℓ), core_arithmetic_eq_lem_7802 (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.propIndicator fun hs => by
      rw [core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_7802 (hmono ℓ), core_arithmetic_eq_lem_7802 (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.propIndicator fun hs => by
      obtain ⟨x, β, hx, h⟩ := CoreArithmeticNs3410.core_arithmetic_prop_lem_3372 hs
      exact ⟨_, _, (matrix_linear_eq_lem_5466 hx β).1, fun ℓ => (core_arithmetic_eq_lem_7802 (hmono ℓ) _).trans_le ((matrix_linear_eq_lem_5466 hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (log_sum_iff_lem.1 h_eq_hyp_2502 _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [core_arithmetic_eq_lem_7802 (hmono ℓ)])
  let D' : ℕ → ArtinGaloisNs950 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => IsCoreArithmeticExistsPred118 (D' ℓ), fun ℓ hℓ => ?_, log_sum_iff_lem.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨core_arithmetic_prop_lem_2536 (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, core_arithmetic_eq_lem_3368 _, fun x β hx => ?_⟩
    refine (core_arithmetic_eq_lem_2244 _ (core_arithmetic_eq_lem_3492 hx β)).trans (combinatorics_graph_eq_of_sum_lem_48 hw (fun ℓ => ?_) (hB _ (matrix_linear_eq_lem_5466 hx β).1) _)
    rw [← core_arithmetic_eq_lem_2244 (D ℓ) (core_arithmetic_eq_lem_3492 hx β)]
    exact (core_arithmetic_le_lem_2120 (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (core_arithmetic_eq_lem_3492 hx β)).trans ((matrix_linear_eq_lem_5466 hx β).2 ℓ)
  · refine (hB (CoreArithmeticNs3410.IsSubmoduleIffPred hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, core_arithmetic_eq_lem_2244 _ hs]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
