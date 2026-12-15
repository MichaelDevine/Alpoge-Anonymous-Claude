import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights

variable {n : ℕ} {σ : Type}

private theorem combinatorics_graph_lt_of_sum_lem_8 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem combinatorics_graph_lt_of_sum_lem_6 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (coreArithmeticDef_992 o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← combinatorics_graph_lt_of_sum_lem_8 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coreArithmeticDef_992]
  split_ifs <;> simp

private theorem combinatorics_graph_lt_lem_704 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (α, j)) l = if l < o α then 1 else 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_476, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [coreArithmeticDef_992]; split_ifs <;> rfl,
    combinatorics_graph_lt_of_sum_lem_8 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem combinatorics_graph_eq_lem_3448 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    Heights.mass_2 n κ (fun j : Fin n => coreArithmeticDef_992 o (α, j)) = o α * κ := by
  rw [Heights.mass_2, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    combinatorics_graph_lt_of_sum_lem_6 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem sum_eq_lem_2596 [Fintype σ] [DecidableEq σ] {A : ConvexMeasureReductionNs} (S : CoreArithmeticNs106 A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    polynomialRingsDef_1168 S (fun q => (coreArithmeticDef_992 o q : ℝ)) (fun q => (coreArithmeticDef_992 o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [polynomialRingsDef_1168, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (coreArithmeticDef_992 o (α, i) : ℝ) * matrixMatrixDef_4 σ n S.κ (α, i) (β, j) * coreArithmeticDef_992 o' (β, j) =
        (coreArithmeticDef_992 o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [matrixMatrixDef_4, Ne.symm hβ]) (by simp),
      ← combinatorics_graph_lt_of_sum_lem_6 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [matrixMatrixDef_4, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    combinatorics_graph_lt_of_sum_lem_6 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem combinatorics_graph_eq_lem_5882 : IsCoreArithmeticEqPred2398 := by
  intro A n S σ _ _ o ho
  have linear_recurrence_eq_lem_476 := S.prop_fld_2326
  refine ⟨?_, ?_, fun α l => combinatorics_graph_lt_lem_704 o (ho α) l, fun o' ho' => sum_eq_lem_2596 S ho ho', ?_⟩
  · simp only [tac_step_4, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [sum_eq_lem_2596 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (coreArithmeticDef_992 o (α, i) : ℝ)).symm,
      combinatorics_graph_lt_of_sum_lem_6 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [combinatorics_graph_lt_lem_704 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [combinatorics_graph_eq_lem_3448 o (ho _), cardDef_82, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
