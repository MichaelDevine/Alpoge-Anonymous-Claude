module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def IsSumLePred (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def ConvexMeasureNs1968 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  IsSumLePred vr (fun (_ : G) _ => D) j < H 0 + IsSumLePred vr n j ∧ H 0 + IsSumLePred vr n j ≤ H j + IsSumLePred vr (fun (_ : G) _ => D) j

def mvpolyPolyIdealDef (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if ConvexMeasureNs1968 H D vr n then 2 ^ (IsSumLePred vr (fun (_ : G) _ => D) (.last r) - IsSumLePred vr n (.last r)) else 0

lemma core_arithmetic_le_lem_1028 (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    IsSumLePred vr n j ≤ card G * (card C * m) := by
  unfold IsSumLePred
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def polynomialRingsDef_1234 (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : WittSubspaceNs304 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_mem_lem_2114 (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), polynomialRingsDef_1234 h D vr n k = h + IsSumLePred vr n j - IsSumLePred vr (fun (_ : G) _ => D) j := by
  simp only [polynomialRingsDef_1234, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, IsSumLePred, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma core_arithmetic_eq_lem_9260 (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    witt_subspace_eq_lem_40 (polynomialRingsDef_1234 h D vr n) = h + IsSumLePred vr n (.last r) - IsSumLePred vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (polynomialRingsDef_1234 h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [polynomialRingsDef_1234, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [witt_subspace_eq_lem_40, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using sum_mem_lem_2114 (D := D) h vr n (.last r)

lemma core_arithmetic_iff_lem_670 (vr : C → Fin r) (n : G → C → ℕ) : IsSumLePred60 H r (polynomialRingsDef_1234 (H 0) D vr n) ↔ ConvexMeasureNs1968 H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [sum_mem_lem_2114] at this; omega
  · have := hw ⟨j, hj⟩; rw [sum_mem_lem_2114 (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma prod_eq_lem_336 (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * abs_le_lem_984 H (r + 1) (tensorLiouvilleDef_130 (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * mvpolyPolyIdealDef H D vr n : ℤ) : ℚ) := by
  have mvpoly_poly_tot_deg_le_lem_206 : tensorLiouvilleDef_130 (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (polynomialRingsDef_1234 (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, tensorLiouvilleDef_130, AddMonoidAlgebra.single_mul_single, one_mul, polynomialRingsDef_1234]
  rw [mvpoly_poly_tot_deg_le_lem_206, abs_le_lem_984, tensor_liouville_eq_lem_390, core_arithmetic_eq_lem_9260, mvpolyPolyIdealDef]
  by_cases hw : ConvexMeasureNs1968 H D vr n
  · have hle : IsSumLePred vr n (.last r) ≤ IsSumLePred vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(core_arithmetic_iff_lem_670 vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (core_arithmetic_iff_lem_670 vr n).1 hw, hw]

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
