module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffDvd
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNePart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart4
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq2208

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem core_arithmetic_eq_of_matrix_lem_298 (t : J → Matrix κ ι ℤ) :
    matrixMatrixDef_262 ℚ (blockDiagonal t) = blockDiagonal fun j => matrixMatrixDef_262 ℚ (t j) :=
  blockDiagonal_map _ _ Int.cast_zero

private theorem matrix_sum_eq_lem_32 : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.ConvexMeasureNs104 (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.matrixDef_868 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) (blockDiagonal t) = ∑ j, d.matrixDef_868 (S j) (t j) := by
  intro I _
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.ConvexMeasureNs104 (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.matrixDef_868 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) (blockDiagonal t) = ∑ j, d.matrixDef_868 (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := Fintype.ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j => S (e j)) (fun j => hS (e j)) (fun j => t (e j)),
      ← d.matrix_linear_eq_of_matrix_lem_244 ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (convex_measure_prop_lem_1702 fun j => hS (e j))]
    congr 1
    · exact MatrixLinearNs2678.submodule_matrix_sum_eq_lem fun x => by
        rw [MatrixLinearNs2678.matrix_linear_iff_lem_1054, matrix_linear_iff_lem_6, matrix_linear_iff_lem_6]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.matrix_linear_eq_zero_of_matrix_lem_46 (convex_measure_prop_lem_1702 hS) (MatrixLinearNs2678.matrix_linear_eq_lem_11300 _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p => (p.1, some p.2),
        fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.ConvexMeasureNs104 (S (some j)) := hS _
    rw [Fintype.sum_option, ← ih _ hS' fun j => t (some j), ← d.matrix_eq_lem_2146 (hS none) (convex_measure_prop_lem_1702 hS'),
      ← d.matrix_linear_eq_of_matrix_lem_244 (e ι) (e κ) (convex_measure_eq_lem_7706 (hS none) (convex_measure_prop_lem_1702 hS'))]
    congr 1
    · exact MatrixLinearNs2678.submodule_matrix_sum_eq_lem fun x => by rw [MatrixLinearNs2678.matrix_linear_iff_lem_1054, matrix_linear_iff_lem_678, matrix_linear_iff_lem_6, matrix_linear_iff_lem_6, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem sum_eq_of_matrix_lem_302 {S : J → A.M.Sub ι} (hS : ∀ j, A.ConvexMeasureNs104 (S j)) (t : J → Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) (blockDiagonal t) = ∑ j, d.convex_measure_eq_lem_7024 (S j) (t j) := by
  rw [← d.matrix_linear_eq_of_matrix_lem_1194 (convex_measure_prop_lem_1702 hS), core_arithmetic_eq_of_matrix_lem_298, matrix_sum_eq_lem_32 d J S hS]
  simp [d.matrix_linear_eq_of_matrix_lem_1194 (hS _)]
theorem sum_eq_of_matrix_lem_102 {S : J → A.M.Sub ι} (hS : ∀ j, A.ConvexMeasureNs104 (S j)) (t : J → Matrix κ ι ℚ) :
    d.matrixDef_868 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) (blockDiagonal t) = ∑ j, d.matrixDef_868 (S j) (t j) :=
  matrix_sum_eq_lem_32 d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem log_card_le_lem_16 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit}
    (hU : A.ConvexMeasureNs104 U) {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : IsAbsMatrixLePred t (q / c : ℚ)) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - ConvexMeasureNs826.matrixLinearDef_900 U) * Real.log c +
      ConvexMeasureNs826.matrixLinearDef_900 U * Real.log q + d.matrixDef_868 S₀ t - d.matrixDef_590 S₀ t U + 3 * coreArithmeticDef_2634 (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [smul_smul, mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.log_card_abs_le_lem_12 h₀ ht hU (div_pos hq hc) hn)).2
  rw [Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.matrix_linear_eq_of_matrix_lem_562 (convex_measure_eq_lem_7706 h₀ hU) _ hc.ne', matrix_eq_lem_624, ht, top_sup_eq, ConvexMeasureNs826.card_eq_lem_38, A.mass,
    abs_of_pos (Rat.cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
theorem core_arithmetic_prop_of_matrix_lem_40 {Γ : A.M.Sub ι'} (hΓ : A.ConvexMeasureNs104 Γ) (h₀ : A.ConvexMeasureNs104 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.ConvexMeasureNs104 (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, IsAbsMatrixLePred (g j) 1) (mvpoly_poly_coeff_eq_lem_106 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) (fromCols r (q • 1)) ≤
      ∑ j, d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * coreArithmeticDef_2634 ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j =>
    blockDiagonal (fun j => fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a =>
    Sum.elim (fun i => fromCols (g p.2) 0 i a) (fun _ => fromCols 0 1 p.2 a) p.1
  have hw j : A.ConvexMeasureNs104 (matrix_linear_prop_lem_1388 S₀ (U j)) := convex_measure_eq_lem_7706 h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [Matrix.mul_apply] <;> simp [T, G, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : IsAbsMatrixLePred G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have h₁ : ((matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)).map G : A.M.Sub _) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => matrix_linear_prop_lem_1388 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine matrix_linear_iff_lem_6.2 fun j => matrix_linear_iff_lem_678.2 ⟨?_, ?_⟩
    · convert mvpoly_poly_coeff_eq_lem_106 j ⟨_, (matrix_linear_iff_lem_678.1 hx).1, rfl⟩ using 1
      funext i; rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12]; simp [G, Fintype.sum_sum_type]
    · convert MatrixLinearNs2678.matrix_linear_iff_lem_502.1 (matrix_linear_iff_lem_678.1 hx).2 j using 1
      funext u; rw [matrix_sum_iff_lem_12]; simp [G, Fintype.sum_sum_type, Matrix.one_apply]
  have le := matrix_le_lem_6 T h₁
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← hT, top] at le
  have key := d.prod_eq_lem_2 (convex_measure_prop_lem_1702 hw) (convex_measure_eq_lem_7706 hΓ (matrix_linear_prop_lem_1896 hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have core_arithmetic_eq_lem_15176 := sum_eq_of_matrix_lem_102 d hw fun j => fromCols (c j • t) (q • 1)
  rw [← d.matrix_linear_eq_of_matrix_lem_244 (Equiv.refl _) (Equiv.punitProd J) (convex_measure_prop_lem_1702 hw), MatrixLinearNs2678.matrix_linear_eq_lem_1576] at core_arithmetic_eq_lem_15176
  erw [core_arithmetic_eq_lem_15176] at key
  simpa using key
omit [DecidableEq J] in
theorem core_arithmetic_lt_of_matrix_lem (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, IsAbsMatrixLePred t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i =>
      Filter.eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i => by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
end CoreArithmeticNs1568
end PlacedTensorLiouville
