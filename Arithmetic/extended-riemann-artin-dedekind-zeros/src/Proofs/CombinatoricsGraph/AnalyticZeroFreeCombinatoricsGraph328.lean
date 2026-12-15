module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearNs254 PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearNs1020 PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearOneNs

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k)

def combinatoricsGraphDef_328 (m : Multiset (Fin k)) : K[X] := (m.map fun v => matrixMatrixDef_274 (D.g v) 0).prod

def combinatoricsGraphDef_600 : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

def IsCardNatDegLePred (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.matrix_linear_le_lem_1634 e (N + Multiset.card m)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (combinatoricsGraphDef_328 D m) N (N + Multiset.card m))

theorem card_nat_deg_abs_le_lem (m : Multiset (Fin k)) : (combinatoricsGraphDef_328 D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [combinatoricsGraphDef_328]
  | cons v m ih =>
    simp only [combinatoricsGraphDef_328, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := matrix_nat_deg_le_lem_2 (D.g v) 0; omega)

theorem card_le_lem_1102 (e : ℕ) : IsCardNatDegLePred D e 0 e = D.polynomialRingsDef_1168 e := by
  simp only [IsCardNatDegLePred, combinatoricsGraphDef_328, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    matrix_coeff_nat_deg_lt_lem, D.matrix_linear_le_lem_1714]
  exact CoreArithmeticNs170.Sub.matrix_eq_lem_2506 _

theorem card_eq_lem_82 {e : ℕ} (he : e ≤ 2 * D.PolynomialRingsNs1248 + 1) : IsCardNatDegLePred D e (combinatoricsGraphDef_600 D) e = D.matrix_linear_le_lem_2438 e e := by
  have hcard : Multiset.card (combinatoricsGraphDef_600 D) = 2 * D.PolynomialRingsNs1248 := by
    rw [combinatoricsGraphDef_600, Multiset.card_bind, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have mvpoly_poly_tot_deg_le_lem_206 : combinatoricsGraphDef_328 D (combinatoricsGraphDef_600 D) = D.matrix_linear_le_lem_1336 := by
    simp [combinatoricsGraphDef_328, combinatoricsGraphDef_600, Multiset.map_bind, Multiset.prod_bind, ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1336,
      Finset.prod_eq_multiset_prod]
  simp only [IsCardNatDegLePred, mvpoly_poly_tot_deg_le_lem_206, ConvexMeasureNs2026.Data2.matrix_linear_le_lem_2438, min_eq_left he]
  rw [hcard]

theorem combinatorics_graph_le_lem_2012 {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.matrix_linear_le_lem_1634 e e').map (matrixDef_328 α β e') ≤ D.matrix_linear_le_lem_1634 e (e' + 1) := by
  rw [CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4, ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1634, ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1634]
  refine iSup_le fun i => ?_
  have hi := i.isLt
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4, CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_coeff_eq_lem_4,
    core_arithmetic_eq_of_nat_deg_lem_4 _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, matrix_linear_eq_lem_7848, matrix_linear_le_lem_550, matrix_linear_le_lem_550]
  refine (WittSubspaceNs806.matrix_sum_le_lem _ _ _).trans (sup_le ?_ ?_)
  · exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem combinatorics_graph_eq_of_nat_deg_lem_4 (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    matrixCoeffDef_6 F (N + 1) (N + j + 1) * matrixDef_328 α β N = matrixDef_328 α β (N + j) * matrixCoeffDef_6 F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [matrix_coeff_eq_lem_4, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 _ (by omega), core_arithmetic_eq_of_nat_deg_lem_4 _ (by omega), mul_comm F]

theorem combinatorics_graph_eq_lem_5366 (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    IsCardNatDegLePred D e (v ::ₘ m) N = (IsCardNatDegLePred D e m (N + 1)).tensorLiouvilleDef_10 (matrixDef_328 (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : matrixMatrixDef_274 (D.g v) 0 * (m.map fun w => matrixMatrixDef_274 (D.g w) 0).prod =
      (m.map fun w => matrixMatrixDef_274 (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [IsCardNatDegLePred, combinatoricsGraphDef_328, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 _ (by omega), matrix_linear_eq_of_mvpoly_poly_lem_444, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem combinatorics_graph_le_of_card_lem_12 {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (IsCardNatDegLePred D e m N).map (matrixDef_328 α β N) ≤ IsCardNatDegLePred D e m (N + 1) := by
  rw [CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4, IsCardNatDegLePred, IsCardNatDegLePred, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    combinatorics_graph_eq_of_nat_deg_lem_4 _ (card_nat_deg_abs_le_lem D m), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 (combinatorics_graph_le_lem_2012 D he α β))

theorem combinatorics_graph_le_of_card_lem_4 {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    IsCardNatDegLePred D e m N ≤ IsCardNatDegLePred D e (v ::ₘ m) N := by
  rw [combinatorics_graph_eq_lem_5366, ← CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4]
  exact combinatorics_graph_le_of_card_lem_12 D he _ _

variable [Infinite K]

theorem combinatorics_graph_eq_lem_1806 {α β : K} (h : D.MatrixLinearNs2764 (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e') = D.matrix_linear_le_lem_1634 e e' := by
  have hab : (α, β) ≠ 0 := by
    rintro h0
    have hα : α = 0 := congrArg Prod.fst h0
    have hβ : β = 0 := congrArg Prod.snd h0
    exact h.1 (by simp [hα, hβ])
  have hq : C α * X + C β ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (fun f => f.coeff 1) h0
    have h_deriv_hyp_28 := congrArg (fun f => f.coeff 0) h0
    simp at h1 h_deriv_hyp_28
    simp [h1, h_deriv_hyp_28]
  refine le_antisymm ?_ (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 (combinatorics_graph_le_lem_2012 D he α β))
  have hC : (D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e') ≤ D.polynomialRingsDef_1168 e' := by
    rw [← D.det_eq_lem_368 h e']
    exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (D.matrix_linear_ne_zero_lem_528 (by omega))
  have mvpoly_poly_coeff_eq_lem_106 : ((D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e')).map (matrixDef_328 α β e') ≤
      (D.matrix_linear_le_lem_1634 e e').map (matrixDef_328 α β e') := by
    rw [← D.matrix_linear_eq_lem_348 hab he]
    exact le_inf (CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _) (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hC)
  have hinj : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixDef_328 α β e') ⊥ = ⊥ := by
    rw [matrix_coeff_eq_lem_4]
    exact matrix_linear_prop_of_nat_deg_lem_2 hq e' 1 natDegree_linear_le
  calc (D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e')
      ≤ ((D.matrix_linear_le_lem_1634 e e').map (matrixDef_328 α β e')).tensorLiouvilleDef_10 (matrixDef_328 α β e') := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 mvpoly_poly_coeff_eq_lem_106
    _ = D.matrix_linear_le_lem_1634 e e' := by rw [CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, hinj, sup_bot_eq]

theorem combinatorics_graph_eq_of_card_lem {α β : K} (h : D.MatrixLinearNs2764 (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (IsCardNatDegLePred D e m (N + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β N) = IsCardNatDegLePred D e m N := by
  rw [IsCardNatDegLePred, IsCardNatDegLePred, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    combinatorics_graph_eq_of_nat_deg_lem_4 _ (card_nat_deg_abs_le_lem D m), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, combinatorics_graph_eq_lem_1806 D h he]

end AnalyticZeroFree
