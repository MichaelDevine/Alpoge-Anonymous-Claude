module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

theorem polynomial_rings_prop_lem_1750 (hN : AbsStruct8) (hP : FinPlaceProdStruct) (hU : IsWittSubspaceEqPred1006)
    (hB : IsWittSubspaceEqPred1294) (hV : DisjointSumStruct) (hC : AbsProdStruct)
    (hA : IsWittSubspaceEqPred1286) : IsWittSubspaceEqPred1282 :=
  fun h_step_hyp_29298 => hA hV (hB hP (hU h_step_hyp_29298 hN)) hC

theorem polynomial_rings_prop_lem_894 (A : ℕ → ℕ → ℕ) (hV : DisjointSumStruct)
    (hU : IsWittSubspaceEqPred584 A) (hA : IsWittSubspaceEqPred428 A) : IsWittSubspaceEqPred1088 A :=
  fun h_step_hyp_29298 => hA hV (hU h_step_hyp_29298)

theorem polynomial_rings_prop_lem_1448 (A : ℕ → ℕ) (h_le_hyp_88 : IsAbsSumExistsPred10) (hCF : IsAbsSumIffPred)
    (h_ne_zero_hyp_832 : IsWittSubspaceEqPred880) (h_eq_hyp_5400 : IsAbsNeZeroPred14) (hV : DisjointSumStruct)
    (h_eq_hyp_3718 : IsWittSubspaceEqPred262 A) (h_lt_hyp_576 : CardStruct64) (h_le_hyp_1800 : IsWittSubspaceEqPred306 A)
    (hAs : IsWittSubspaceEqPred528 A) : IsWittSubspaceEqPred454 A :=
  fun IsConvexMeasureExistsPred82 => hAs (h_le_hyp_1800 (h_ne_zero_hyp_832 h_le_hyp_88 hCF) h_eq_hyp_5400 hV (h_eq_hyp_3718 IsConvexMeasureExistsPred82) h_lt_hyp_576) (h_ne_zero_hyp_832 h_le_hyp_88 hCF)

theorem polynomial_rings_prop_lem_1806 (h_le_hyp_88 : IsAbsSumExistsPred10) (hCF : IsAbsSumIffPred)
    (h_ne_zero_hyp_832 : IsWittSubspaceEqPred880) (h_eq_hyp_5400 : IsAbsNeZeroPred14) (hV : DisjointSumStruct)
    (h_eq_hyp_3718 : ∀ A, IsWittSubspaceEqPred262 A) (h_lt_hyp_576 : CardStruct64) (h_le_hyp_1800 : ∀ A, IsWittSubspaceEqPred306 A)
    (hAs : ∀ A, IsWittSubspaceEqPred528 A) : IsWittSubspaceEqPred1472 := by
  intro IsConvexMeasureExistsPred82
  choose A hA using IsConvexMeasureExistsPred82
  exact ⟨matrixDef_480 A, polynomial_rings_prop_lem_1448 A h_le_hyp_88 hCF h_ne_zero_hyp_832 h_eq_hyp_5400 hV (h_eq_hyp_3718 A) h_lt_hyp_576 (h_le_hyp_1800 A)
    (hAs A) hA⟩

theorem polynomial_rings_prop_lem_598 (h_le_hyp_88 : IsAbsSumExistsPred10) (hCF : IsAbsSumIffPred)
    (h_ne_zero_hyp_832 : IsWittSubspaceEqPred880) (h_eq_hyp_5400 : IsAbsNeZeroPred14) (hV : DisjointSumStruct)
    (h_eq_hyp_3718 : ∀ A, IsWittSubspaceEqPred262 A) (h_lt_hyp_576 : CardStruct64) (h_le_hyp_1800 : ∀ A, IsWittSubspaceEqPred306 A)
    (hAs : ∀ A, IsWittSubspaceEqPred528 A) (hS : IsComputableEqPred78) (hBC : IsComputableEqPred128) :
    IsWittSubspaceEqPred740 := by
  rintro ⟨A, h_step_hyp_34548, hA⟩
  exact hS (fun x => matrixDef_480 A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A h_step_hyp_34548)
    (polynomial_rings_prop_lem_1448 A h_le_hyp_88 hCF h_ne_zero_hyp_832 h_eq_hyp_5400 hV (h_eq_hyp_3718 A) h_lt_hyp_576 (h_le_hyp_1800 A) (hAs A) hA)

theorem polynomial_rings_prop_lem_176 (hN : AbsStruct8) (hP : FinPlaceProdStruct) (hU : IsWittSubspaceEqPred1006)
    (hB : IsWittSubspaceEqPred1294) (hV : DisjointSumStruct) (hC : AbsProdStruct)
    (hA : IsWittSubspaceEqPred1286) (h_step_hyp_15192 : WittSubspaceStruct274) (hW : IsWittSubspaceEqPred470) :
    IsWittSubspaceEqPred1452 := by
  intro h_step_hyp_29298 K _ _ N k m B A G combinatoricsGraphDef_90
  have hE := polynomial_rings_prop_lem_1750 hN hP hU hB hV hC hA h_step_hyp_29298
  have h_closed_hyp_32 : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => matrixMatrixDef_36 B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => matrixMatrixDef_36 B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [h_closed_hyp_32]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW h_step_hyp_15192 K N k B A combinatoricsGraphDef_90 (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => matrixMatrixDef_36 B A n x.1 x.2) (G l) = 0}
      = {n | multiTorusFourierSum a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end Arithmetic2.Roth.Subspace2
