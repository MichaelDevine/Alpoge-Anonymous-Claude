module
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixMatrix22Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs1942
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem combinatorics_graph_mem_lem_362 (S : A.M.Sub ι) : (fun _ : ι => (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem combinatorics_graph_eq_lem_5618 (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (matrix_linear_prop_lem_1388 S T) = T :=
  submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_132]
    simp [combinatorics_graph_mem_lem_362]

private theorem combinatorics_graph_eq_lem_544 (S : A.M.Sub ι) (T : A.M.Sub κ) : core_arithmetic_eq_lem_20108 (matrix_linear_prop_lem_1388 S T) = S :=
  submodule_matrix_sum_eq_lem fun x => by
    rw [abs_iff_lem_30]
    constructor
    · rintro ⟨z, hz⟩
      exact ((matrix_linear_iff_lem_132 _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (matrix_linear_iff_lem_132 _ _ _).2 ⟨hx, combinatorics_graph_mem_lem_362 T⟩⟩

private theorem combinatorics_graph_eq_lem_4770 (S : A.M.Sub ι) (T : A.M.Sub κ) : ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_1388 S T) = ConvexMeasureNs826.matrixLinearDef_900 S + ConvexMeasureNs826.matrixLinearDef_900 T := by
  have h := matrix_linear_eq_lem_10212 (matrix_linear_prop_lem_1388 S T)
  rw [combinatorics_graph_eq_lem_5618, combinatorics_graph_eq_lem_544] at h
  linarith

theorem combinatorics_graph_prop_lem_128 {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.ConvexMeasureNs1416 S α s) (hT : A.ConvexMeasureNs1416 T α s') :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 S T) α (s + s') := by
  have h1 : A.ConvexMeasureNs1416 (flat (matrix_linear_prop_lem_1388 S T)) α s' := by rw [combinatorics_graph_eq_lem_5618]; exact hT
  have h2 : A.ConvexMeasureNs1416 (core_arithmetic_eq_lem_20108 (matrix_linear_prop_lem_1388 S T)) α s := by rw [combinatorics_graph_eq_lem_544]; exact hS
  exact (ConvexMeasureNs1416.core_arithmetic_exists_lem_4 h1 h2).mono (by linarith [ENNReal.toReal_nonneg (a := A.logPrimeSumDef_10 (matrixDef_212 ι κ) (matrix_linear_prop_lem_1388 S T))])

def IsCombinatoricsGraphIffPred14 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  combinatoricsGraphDef_24 (Equiv.sumSumSumComm ι κ μ ν) (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 Y Z))

theorem combinatorics_graph_iff_lem_388 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (IsCombinatoricsGraphIffPred14 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  have h : (fun j => Sum.elim x z (Equiv.sumSumSumComm ι κ μ ν (.inl j))) =
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) := by
    funext j; cases j <;> rfl
  rw [IsCombinatoricsGraphIffPred14, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, h]
  rfl

theorem combinatorics_graph_eq_lem_4848 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (IsCombinatoricsGraphIffPred14 X Y Z) = matrix_linear_prop_lem_1388 (flat X) Z :=
  submodule_matrix_sum_eq_lem fun z => by
    rw [matrix_linear_iff_lem_1040, combinatorics_graph_iff_lem_388, matrix_linear_iff_lem_132, matrix_linear_iff_lem_1040]
    simp [combinatorics_graph_mem_lem_362]

theorem combinatorics_graph_eq_lem_1744 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    core_arithmetic_eq_lem_20108 (IsCombinatoricsGraphIffPred14 X Y Z) = matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) Y :=
  submodule_matrix_sum_eq_lem fun x => by
    rw [abs_iff_lem_30, matrix_linear_iff_lem_132, abs_iff_lem_30]
    constructor
    · rintro ⟨z, hz⟩
      rw [combinatorics_graph_iff_lem_388] at hz
      exact ⟨⟨fun k => z (.inl k), hz.1⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      refine ⟨Sum.elim z 0, ?_⟩
      rw [combinatorics_graph_iff_lem_388]
      exact ⟨hz, hy, combinatorics_graph_mem_lem_362 Z⟩

private theorem combinatorics_graph_eq_lem_3516 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.logPrimeSumDef_10 (matrixDef_212 (ι ⊕ μ) (κ ⊕ ν)) (IsCombinatoricsGraphIffPred14 X Y Z) = A.logPrimeSumDef_10 (matrixDef_212 ι κ) X + A.logPrimeSumDef_10 (matrixDef_212 μ ν) (matrix_linear_prop_lem_1388 Y Z) := by
  have e1 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inl i)) = .inl (.inl i) := fun _ => rfl
  have e2 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inr i)) = .inr (.inl i) := fun _ => rfl
  have matrix_linear_eq_lem_9940 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inl i)) = .inl (.inr i) := fun _ => rfl
  have matrix_linear_eq_lem_662 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inr i)) = .inr (.inr i) := fun _ => rfl
  have h : ∀ k i, matrixDef_212 (ι ⊕ μ) (κ ⊕ ν) ((Equiv.refl _) k) (Equiv.sumSumSumComm ι κ μ ν i) =
      Matrix.fromBlocks (matrixDef_212 ι κ) 0 0 (matrixDef_212 μ ν) k i := by
    rintro (k | k) ((i | i) | (i | i)) <;> simp only [Equiv.refl_apply] <;>
      (first | rw [e1] | rw [e2] | rw [matrix_linear_eq_lem_9940] | rw [matrix_linear_eq_lem_662]) <;> simp [matrixDef_212, Matrix.fromBlocks] <;> split_ifs <;> simp_all
  rw [IsCombinatoricsGraphIffPred14, combinatorics_graph_eq_of_matrix_lem_68 _ _ h, matrix_eq_lem_1292]

theorem combinatorics_graph_le_lem_2764 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.logPrimeSumDef_10 (matrixDef_212 ι κ) X ≤ A.logPrimeSumDef_10 (matrixDef_212 _ _) (IsCombinatoricsGraphIffPred14 X Y Z) := by
  rw [combinatorics_graph_eq_lem_3516]
  exact le_self_add

theorem combinatorics_graph_prop_lem_1422 {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.ConvexMeasureNs104 X) (hY : A.ConvexMeasureNs104 Y)
    (IsConvexMeasureExistsPred82 : A.ConvexMeasureNs104 Z) (hopen : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (flat X) Z) α s') (h_step_hyp_51346 : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) Y) α s) :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 Y Z)) α (s + s' + A.tau_2 (matrixDef_212 ι κ) X) := by
  have h1 : A.ConvexMeasureNs1416 (flat (IsCombinatoricsGraphIffPred14 X Y Z)) α s' := by rw [combinatorics_graph_eq_lem_4848]; exact hopen
  have h2 : A.ConvexMeasureNs1416 (core_arithmetic_eq_lem_20108 (IsCombinatoricsGraphIffPred14 X Y Z)) α s := by rw [combinatorics_graph_eq_lem_1744]; exact h_step_hyp_51346
  have hfin : A.logPrimeSumDef_10 (matrixDef_212 (ι ⊕ μ) (κ ⊕ ν)) (IsCombinatoricsGraphIffPred14 X Y Z) ≠ ∞ := by
    rw [combinatorics_graph_eq_lem_3516]
    exact ENNReal.add_ne_top.2 ⟨matrix_linear_ne_of_matrix_lem _ hX, matrix_linear_ne_of_matrix_lem _ (convex_measure_eq_lem_7706 hY IsConvexMeasureExistsPred82)⟩
  have hle := ENNReal.toReal_mono hfin (combinatorics_graph_le_lem_2764 X Y Z)
  rw [← matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ hX)] at hle
  have h3 : A.ConvexMeasureNs1416 (IsCombinatoricsGraphIffPred14 X Y Z) α (s + s' + A.tau_2 (matrixDef_212 ι κ) X) :=
    (ConvexMeasureNs1416.core_arithmetic_exists_lem_4 h1 h2).mono (by linarith)
  exact (MatrixLinearNs62.symm ⟨Equiv.sumSumSumComm ι κ μ ν, rfl⟩ : MatrixLinearNs62 (IsCombinatoricsGraphIffPred14 X Y Z) (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 Y Z))).combinatorics_graph_prop_lem_670 h3

theorem combinatorics_graph_prop_lem_46 {X : A.M.Sub (ι ⊕ κ)} (hX : A.ConvexMeasureNs104 X) (hmid : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (flat X) (core_arithmetic_eq_lem_20108 X)) α s)
    (q : ℕ) :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) (card_eq_lem_300 q X)) α (α * ConvexMeasureNs826.matrixLinearDef_900 (core_arithmetic_eq_lem_20108 X) + q * (s + A.tau_2 (matrixDef_212 ι κ) X)) := by
  induction q with
  | zero =>
    exact ((matrix_linear_eq_lem_5718 (core_arithmetic_eq_lem_20108 X) (card_eq_lem_300 0 X)).symm.combinatorics_graph_prop_lem_670 (ConvexMeasureNs1416.matrix_log_inj_exists_lem _ α)).mono (by simp)
  | succ q ih =>
    have h_step_hyp_49114 : A.ConvexMeasureNs104 (core_arithmetic_eq_lem_20108 X) := matrix_eq_lem_2464 _ hX
    have h1 := combinatorics_graph_prop_lem_1422 hX (combinatorics_graph_eq_lem_3834 q hX) h_step_hyp_49114 hmid ih
    have hiso : MatrixLinearNs62 (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 (card_eq_lem_300 q X) (core_arithmetic_eq_lem_20108 X))) (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) (card_eq_lem_300 (q + 1) X)) :=
      ((matrix_linear_prop_lem_228 X (card_eq_lem_300 q X) (core_arithmetic_eq_lem_20108 X)).symm.trans (matrix_linear_eq_lem_2712 _ _)).trans
        ((MatrixLinearNs62.core_arithmetic_eq_lem_114 _).matrix_linear_prop_lem_1388 (matrix_inj_eq_lem_36 q X))
    exact (hiso.combinatorics_graph_prop_lem_670 h1).mono (le_of_eq (by push_cast; ring))

theorem combinatorics_graph_prop_lem_1274 {X : A.M.Sub (ι ⊕ κ)} (hX : A.ConvexMeasureNs104 X) (hmid : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (flat X) (core_arithmetic_eq_lem_20108 X)) α s)
    (q : ℕ) : A.ConvexMeasureNs1416 (card_eq_lem_300 (q + 1) X) α (α * ConvexMeasureNs826.matrixLinearDef_900 X + q * s + (q + 1) * A.tau_2 (matrixDef_212 ι κ) X) := by
  have h0 : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (flat X) (card_eq_lem_300 0 X)) α (α * ConvexMeasureNs826.matrixLinearDef_900 (flat X)) :=
    (matrix_linear_eq_lem_5718 (flat X) (card_eq_lem_300 0 X)).symm.combinatorics_graph_prop_lem_670 (ConvexMeasureNs1416.matrix_log_inj_exists_lem _ α)
  have h1 := combinatorics_graph_prop_lem_1422 hX (combinatorics_graph_eq_lem_3834 q hX) (combinatorics_graph_eq_lem_3834 0 hX) h0 (combinatorics_graph_prop_lem_46 hX hmid q)
  have hiso : MatrixLinearNs62 (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 (card_eq_lem_300 q X) (card_eq_lem_300 0 X))) (card_eq_lem_300 (q + 1) X) :=
    ((MatrixLinearNs62.core_arithmetic_eq_lem_114 X).matrix_linear_prop_lem_1388 (matrix_linear_eq_lem_5718 _ _)).trans (matrix_inj_eq_lem_36 q X)
  have h_eq_hyp_4572 := matrix_linear_eq_lem_10212 X
  exact (hiso.combinatorics_graph_prop_lem_670 h1).mono (le_of_eq (by linear_combination (-α) * h_eq_hyp_4572))

theorem sum_prop_lem_96 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.IsAbsExistsPred4) (hc : MatrixLinearNs62 (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 I K) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) (matrix_linear_prop_lem_1388 S T))
    (hl : ConvexMeasureNs826.matrixLinearDef_900 K + ConvexMeasureNs826.matrixLinearDef_900 I = ConvexMeasureNs826.matrixLinearDef_900 S) (n : ℕ) (h : A.ConvexMeasureNs1416 (card_eq_lem_300 n S) α s) :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n K) (card_eq_lem_300 n I)) α (s - n * ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j))) := by
  have hT : ConvexMeasureNs826.matrixLinearDef_900 T = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (U j) := by
    have h' := hc.matrix_linear_eq_lem_11716
    simp only [combinatorics_graph_eq_lem_4770, sum_eq_lem_2432] at h'
    linarith
  have h2 : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n S) (card_eq_lem_300 n T)) α (s + α * (n * ConvexMeasureNs826.matrixLinearDef_900 T)) := by
    have h' := combinatorics_graph_prop_lem_128 h (ConvexMeasureNs1416.matrix_log_inj_exists_lem (card_eq_lem_300 n T) α)
    rwa [sum_eq_lem_2480] at h'
  have core_arithmetic_le_lem_4728 : MatrixLinearNs62 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n S) (card_eq_lem_300 n T)) (card_eq_lem_300 n (matrix_linear_prop_lem_1388 S T)) := (matrix_linear_prop_lem_2134 n S T).symm
  have core_arithmetic_le_lem_2850 : MatrixLinearNs62 (card_eq_lem_300 n (matrix_linear_prop_lem_1388 S T)) (card_eq_lem_300 n (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 I K) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U))) := hc.symm.card_eq_lem_300 n
  have core_arithmetic_le_lem_3670 : MatrixLinearNs62 (card_eq_lem_300 n (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 I K) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U))) (matrix_linear_prop_lem_1388 (card_eq_lem_300 n (matrix_linear_prop_lem_1388 I K)) (card_eq_lem_300 n (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U))) :=
    matrix_linear_prop_lem_2134 n _ _
  have core_arithmetic_le_lem_3792 : MatrixLinearNs62 (card_eq_lem_300 n (matrix_linear_prop_lem_1388 I K)) (matrix_linear_prop_lem_1388 (card_eq_lem_300 n K) (card_eq_lem_300 n I)) :=
    (matrix_linear_prop_lem_2134 n I K).trans (matrix_linear_eq_lem_2712 _ _)
  have core_arithmetic_le_lem_5312 : MatrixLinearNs62 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n (matrix_linear_prop_lem_1388 I K)) (card_eq_lem_300 n (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)))
      (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n K) (card_eq_lem_300 n I)) (card_eq_lem_300 n (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U))) := core_arithmetic_le_lem_3792.matrix_linear_prop_lem_1388 (MatrixLinearNs62.core_arithmetic_eq_lem_114 _)
  have h3 := (core_arithmetic_le_lem_4728.trans (core_arithmetic_le_lem_2850.trans (core_arithmetic_le_lem_3670.trans core_arithmetic_le_lem_5312))).combinatorics_graph_prop_lem_670 h2
  rw [matrix_linear_eq_lem_3864] at h3
  have h4 := ConvexMeasureNs1416.core_arithmetic_eq_lem_5888 (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1) h3
  refine h4.mono (le_of_eq ?_)
  simp only [sumDef_354, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hT]
  ring

end MatrixLinearNs1942
end MatrixLinearNs110
end PlacedTensorLiouville
