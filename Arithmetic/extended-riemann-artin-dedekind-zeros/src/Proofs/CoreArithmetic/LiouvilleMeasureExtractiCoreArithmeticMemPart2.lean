module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3410CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs3410SumBelowPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3410RelValid

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

open CoreArithmeticNs3410 in
theorem core_arithmetic_mem_of_prime_lem_6 (I : Finset matrixDef_658) (E : Finset ℝ) (J : MatrixStruct66 matrixDef_658) (matrix_linear_le_lem_250 : IsTensorLiouvilleEqPred54 I E J)
    (hdiag : SumStruct120 I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → MatrixStruct66 matrixDef_658)
    (hq : ∀ ℓ ∈ P, TensorLiouvilleStruct6 I E (q ℓ) J ℓ ∧ IsTensorLiouvilleLePred6 I E (q ℓ) ∧ TensorLiouvilleStruct20 I E (q ℓ))
    (h_eq_hyp_2502 : LogSumStruct8 I E J P q) :
    ∃ Δ : ℕ → MatrixStruct66 matrixDef_658, (∀ ℓ ∈ P, TensorLiouvilleStruct6 I E (Δ ℓ) J ℓ ∧ IsTensorLiouvilleEqPred54 I E (Δ ℓ) ∧ SumStruct120 I E (Δ ℓ)) ∧
      LogSumStruct8 I E J P Δ := by
  classical
  have hm : ∀ ℓ ∈ P, IsMatrixNeZeroPred10 I E (q ℓ) := fun ℓ h => (hq ℓ h).1.mono
  set W : ℝ := ∑ ℓ : P, Real.log ((ℓ : ℕ) : ℝ)
  have hW : W = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ : ℕ => Real.log ℓ
  have hw : ∀ ℓ : P, 0 < Real.log ((ℓ : ℕ) : ℝ) := fun ℓ =>
    Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := sum_le_lem_94 (B := coreArithmeticDef_2460 matrix_linear_le_lem_250 hdiag W) hw
    (fun ℓ => coreArithmeticDef_1586 (q ℓ))
    (fun ℓ a b => a.propIndicator fun hs => b.propIndicator fun hs' => by
      simpa only [core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_7802 (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.1 _ _ hs hs')
    (fun ℓ a => a.propIndicator fun hs => by
      simpa only [core_arithmetic_eq_lem_828, core_arithmetic_eq_lem_7802 (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.propIndicator fun hs => by
      obtain ⟨x, β, hx, hrel⟩ := CoreArithmeticNs3410.core_arithmetic_prop_lem_3372 hs
      refine ⟨CoreArithmeticNs3410.IsSubmoduleIffPred (core_arithmetic_eq_lem_3492 hx β), ∑ j, β j,
        ⟨⟨core_arithmetic_eq_lem_3492 hx β⟩, rfl, sum_prop_lem_102 hdiag hx β⟩, fun ℓ => ?_, fun ℓ => hrel _ (hm ℓ ℓ.2)⟩
      rw [core_arithmetic_eq_lem_7802 (hm ℓ ℓ.2)]
      exact ((hq ℓ ℓ.2).1.le _ (core_arithmetic_eq_lem_3492 hx β)).trans_eq (hdiag x β hx))
    (fun x hx => by
      obtain ⟨a, ha, h⟩ := hx
      rw [ha]
      exact (log_sum_iff_lem.1 h_eq_hyp_2502 a.s a.valid x.2 (hW ▸ h)).trans_eq ((sum_coe_sort P _).symm.trans
        (sum_congr rfl fun ℓ _ => by rw [core_arithmetic_eq_lem_7802 (hm ℓ ℓ.2)])))
  let D' : ℕ → ArtinGaloisNs950 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD' : ∀ ℓ (h : ℓ ∈ P), D' ℓ = D ⟨ℓ, h⟩ := fun ℓ h => dite_eq_left h
  have hΔ : ∀ ℓ ∈ P, ∀ a b c, MatrixLinearNs100 (coreArithmeticDef_1586 (q ℓ)) a b c → D' ℓ a ≤ D' ℓ b + c := fun ℓ h =>
    hD' ℓ h ▸ hD ⟨ℓ, h⟩
  have hS : LogSumStruct8 I E J P fun ℓ => IsCoreArithmeticExistsPred118 (D' ℓ) := log_sum_iff_lem.2 fun s hs r hr =>
    (hB (CoreArithmeticNs3410.IsSubmoduleIffPred hs, r) ⟨⟨hs⟩, rfl, hW ▸ hr⟩).trans_eq ((sum_congr rfl fun ℓ _ => by
      rw [core_arithmetic_eq_lem_2244 _ hs, hD' ℓ ℓ.2]).trans (sum_coe_sort P fun ℓ => Real.log ℓ * IsCoreArithmeticExistsPred118 (D' ℓ) s))
  refine ⟨_, fun ℓ h => ⟨core_arithmetic_prop_lem_2536 (hΔ ℓ h) (hq ℓ h).1 (hq ℓ h).2.1, core_arithmetic_eq_lem_3368 _,
    fun x β hx => ?_⟩, hS⟩
  have hd := core_arithmetic_eq_lem_3492 hx β
  refine combinatorics_graph_eq_of_sum_lem_48 hw (t := fun ℓ : P => IsCoreArithmeticExistsPred118 (D' ℓ) (WittSubspaceNs1120.prod_eq_lem_8 x β)) (fun ℓ => ?_) ?_ ⟨ℓ, h⟩
  · exact ((core_arithmetic_le_lem_2120 (hΔ ℓ ℓ.2) (hm ℓ ℓ.2) (hq ℓ ℓ.2).2.1 hd).trans
      ((hq ℓ ℓ.2).1.le _ hd)).trans_eq (hdiag x β hx)
  · exact (log_sum_iff_lem.1 hS _ hd (W * ∑ j, β j) (hW ▸ sum_prop_lem_102 hdiag hx β)).trans_eq
      (sum_coe_sort P _).symm

end PlacedTensorLiouville.LiouvilleMeasureExtraction
