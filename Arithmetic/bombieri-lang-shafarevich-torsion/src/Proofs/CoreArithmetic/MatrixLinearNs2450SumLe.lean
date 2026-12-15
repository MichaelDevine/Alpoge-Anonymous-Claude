module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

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
    IsSumLePred vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def polynomialRingsDef_1234 (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : WittSubspaceNs304 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_mem_lem_2114 (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), polynomialRingsDef_1234 h D vr n k = h + IsSumLePred vr n j - IsSumLePred vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [polynomialRingsDef_1234, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [IsSumLePred, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma core_arithmetic_eq_lem_9260 (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    witt_subspace_eq_lem_40 (polynomialRingsDef_1234 h D vr n) = h + IsSumLePred vr n (.last r) - IsSumLePred vr (fun (_ : G) _ => D) (.last r) := by
  rw [← sum_mem_lem_2114, witt_subspace_eq_lem_40]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have core_arithmetic_exists_lem_758 : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le core_arithmetic_exists_lem_758).ne
  have h0 : 0 ≠ k := by omega
  simp [polynomialRingsDef_1234, this, h0] at hk

lemma core_arithmetic_iff_lem_670 (vr : C → Fin r) (n : G → C → ℕ) : IsSumLePred60 H r (polynomialRingsDef_1234 (H 0) D vr n) ↔ ConvexMeasureNs1968 H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [sum_mem_lem_2114] at this; omega
  · have := h ⟨j, hj⟩
    have e := sum_mem_lem_2114 (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma sum_prod_mem_lem_2 {X : Type} (S : Finset X) (e : X → WittSubspaceNs304) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : ConvexMeasureNs1494) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma prod_eq_lem_336 (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * abs_le_lem_984 H (r + 1) (tensorLiouvilleDef_130 (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * mvpolyPolyIdealDef H D vr n : ℤ) : ℚ) := by
  simp only [sum_prod_mem_lem_2, tensorLiouvilleDef_130, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [abs_le_lem_984, tensor_liouville_eq_lem_390]
  change _ * (if IsSumLePred60 H (r + 1) (polynomialRingsDef_1234 (H 0) D vr n) then _ * (2 : ℚ) ^ (-witt_subspace_eq_lem_40 (polynomialRingsDef_1234 (H 0) D vr n)) else 0) = _
  rw [core_arithmetic_iff_lem_670, mvpolyPolyIdealDef, core_arithmetic_eq_lem_9260]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
