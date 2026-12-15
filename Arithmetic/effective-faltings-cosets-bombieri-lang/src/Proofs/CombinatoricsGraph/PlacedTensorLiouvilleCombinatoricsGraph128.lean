module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixMatrix22

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs1942
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem combinatorics_graph_prop_lem_128 {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.ConvexMeasureNs1416 S α s) (hT : A.ConvexMeasureNs1416 T α s') :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 S T) α (s + s') := by
  have h1 : flat (matrix_linear_prop_lem_1388 S T) = T := submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_132]
    exact and_iff_right S.1.zero_mem
  have h2 : core_arithmetic_eq_lem_20108 (matrix_linear_prop_lem_1388 S T) = S := submodule_matrix_sum_eq_lem fun x => by
    simp only [abs_iff_lem_30, matrix_linear_iff_lem_132]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (ConvexMeasureNs1416.core_arithmetic_exists_lem_4 (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def IsCombinatoricsGraphIffPred14 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  combinatoricsGraphDef_24 (Equiv.sumSumSumComm ι κ μ ν) (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 Y Z))

theorem combinatorics_graph_iff_lem_388 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (IsCombinatoricsGraphIffPred14 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [IsCombinatoricsGraphIffPred14, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem combinatorics_graph_eq_lem_4848 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (IsCombinatoricsGraphIffPred14 X Y Z) = matrix_linear_prop_lem_1388 (flat X) Z :=
  submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_lem_1040, combinatorics_graph_iff_lem_388, matrix_linear_iff_lem_132, matrix_linear_iff_lem_1040]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem combinatorics_graph_eq_lem_1744 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    core_arithmetic_eq_lem_20108 (IsCombinatoricsGraphIffPred14 X Y Z) = matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) Y :=
  submodule_matrix_sum_eq_lem fun x => by
    simp only [abs_iff_lem_30, combinatorics_graph_iff_lem_388, matrix_linear_iff_lem_132]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem combinatorics_graph_le_lem_2764 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.logPrimeSumDef_10 (matrixDef_212 ι κ) X ≤ A.logPrimeSumDef_10 (matrixDef_212 _ _) (IsCombinatoricsGraphIffPred14 X Y Z) := by
  rw [IsCombinatoricsGraphIffPred14, combinatorics_graph_eq_of_matrix_lem_68 _ (.refl _) (t := Matrix.fromBlocks (matrixDef_212 ι κ) 0 0 (matrixDef_212 μ ν)), matrix_eq_lem_1292]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [matrixDef_212, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [matrixDef_212, Equiv.sumSumSumComm, hi]
    all_goals simp [matrixDef_212]

theorem combinatorics_graph_prop_lem_1422 {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.ConvexMeasureNs104 X) (hY : A.ConvexMeasureNs104 Y)
    (IsConvexMeasureExistsPred82 : A.ConvexMeasureNs104 Z) (hopen : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (flat X) Z) α s') (h_step_hyp_51346 : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) Y) α s) :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 Y Z)) α (s + s' + A.tau_2 (matrixDef_212 ι κ) X) := by
  rw [← combinatorics_graph_eq_lem_4848 X Y Z] at hopen
  rw [← combinatorics_graph_eq_lem_1744 X Y Z] at h_step_hyp_51346
  have hw : A.ConvexMeasureNs104 (IsCombinatoricsGraphIffPred14 X Y Z) := matrix_eq_lem_2464 _ (convex_measure_eq_lem_7706 hX (convex_measure_eq_lem_7706 hY IsConvexMeasureExistsPred82))
  refine (MatrixLinearNs62.symm ⟨_, rfl⟩).combinatorics_graph_prop_lem_670 ((hopen.core_arithmetic_exists_lem_4 h_step_hyp_51346).mono ?_)
  rw [matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ hX)]
  gcongr
  · exact matrix_linear_ne_of_matrix_lem _ hw
  · exact combinatorics_graph_le_lem_2764 X Y Z

theorem combinatorics_graph_prop_lem_46 {X : A.M.Sub (ι ⊕ κ)} (hX : A.ConvexMeasureNs104 X) (hmid : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (flat X) (core_arithmetic_eq_lem_20108 X)) α s)
    (q : ℕ) :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) (card_eq_lem_300 q X)) α (α * ConvexMeasureNs826.matrixLinearDef_900 (core_arithmetic_eq_lem_20108 X) + q * (s + A.tau_2 (matrixDef_212 ι κ) X)) := by
  induction q with
  | zero => simpa using (matrix_linear_eq_lem_5718 _ (card_eq_lem_300 0 X)).symm.combinatorics_graph_prop_lem_670 (ConvexMeasureNs1416.matrix_log_inj_exists_lem (core_arithmetic_eq_lem_20108 X) α)
  | succ q ih =>
    have h := combinatorics_graph_prop_lem_1422 hX (combinatorics_graph_eq_lem_3834 q hX) (matrix_eq_lem_2464 _ hX) hmid ih
    have e : MatrixLinearNs62 (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 (card_eq_lem_300 q X) (core_arithmetic_eq_lem_20108 X))) (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) (card_eq_lem_300 (q + 1) X)) :=
      (matrix_linear_prop_lem_228 _ _ _).symm.trans (((matrix_inj_eq_lem_36 q X).matrix_linear_prop_lem_1388 (.core_arithmetic_eq_lem_114 _)).trans (matrix_linear_eq_lem_2712 _ _))
    refine (e.combinatorics_graph_prop_lem_670 h).mono (le_of_eq ?_)
    push_cast
    ring

theorem combinatorics_graph_prop_lem_1274 {X : A.M.Sub (ι ⊕ κ)} (hX : A.ConvexMeasureNs104 X) (hmid : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (flat X) (core_arithmetic_eq_lem_20108 X)) α s)
    (q : ℕ) : A.ConvexMeasureNs1416 (card_eq_lem_300 (q + 1) X) α (α * ConvexMeasureNs826.matrixLinearDef_900 X + q * s + (q + 1) * A.tau_2 (matrixDef_212 ι κ) X) := by
  have h := combinatorics_graph_prop_lem_1422 hX (combinatorics_graph_eq_lem_3834 q hX) (convex_measure_eq_lem_6724 (ι := Empty))
    ((matrix_linear_eq_lem_5718 _ _).symm.combinatorics_graph_prop_lem_670 (ConvexMeasureNs1416.matrix_log_inj_exists_lem (flat X) α)) (combinatorics_graph_prop_lem_46 hX hmid q)
  have e : MatrixLinearNs62 (matrix_linear_prop_lem_1388 X (matrix_linear_prop_lem_1388 (card_eq_lem_300 q X) (⊥ : A.M.Sub Empty))) (card_eq_lem_300 (q + 1) X) :=
    ((MatrixLinearNs62.core_arithmetic_eq_lem_114 X).matrix_linear_prop_lem_1388 (matrix_linear_eq_lem_5718 _ _)).trans (matrix_inj_eq_lem_36 q X)
  refine (e.combinatorics_graph_prop_lem_670 h).mono (le_of_eq ?_)
  rw [← matrix_linear_eq_lem_10212 X]
  ring

theorem sum_prop_lem_96 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.IsAbsExistsPred4) (hc : MatrixLinearNs62 (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 I K) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) (matrix_linear_prop_lem_1388 S T))
    (hl : ConvexMeasureNs826.matrixLinearDef_900 K + ConvexMeasureNs826.matrixLinearDef_900 I = ConvexMeasureNs826.matrixLinearDef_900 S) (n : ℕ) (h : A.ConvexMeasureNs1416 (card_eq_lem_300 n S) α s) :
    A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n K) (card_eq_lem_300 n I)) α (s - n * ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j))) := by
  have hT : ConvexMeasureNs826.matrixLinearDef_900 T = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (U j) := by
    have := hc.matrix_linear_eq_lem_11716
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_204, sum_eq_lem_2432] at this
    linarith
  have e : MatrixLinearNs62 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n S) (card_eq_lem_300 n T))
      (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 (card_eq_lem_300 n K) (card_eq_lem_300 n I)) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : μ × Fin n => U p.1)) := by
    rw [← matrix_linear_eq_lem_3864]
    exact (matrix_linear_prop_lem_2134 n S T).symm.trans <| (hc.symm.card_eq_lem_300 n).trans <|
      (matrix_linear_prop_lem_2134 n (matrix_linear_prop_lem_1388 I K) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)).trans <|
        ((matrix_linear_prop_lem_2134 n I K).trans (matrix_linear_eq_lem_2712 _ _)).matrix_linear_prop_lem_1388 (.core_arithmetic_eq_lem_114 _)
  have h' := ConvexMeasureNs1416.core_arithmetic_eq_lem_5888 (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.combinatorics_graph_prop_lem_670 (combinatorics_graph_prop_lem_128 h (ConvexMeasureNs1416.matrix_log_inj_exists_lem (card_eq_lem_300 n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [sumDef_354, sum_eq_lem_2480, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end MatrixLinearNs1942
end MatrixLinearNs110
end PlacedTensorLiouville
