module
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2
public import Proofs.MatrixLinear.MatrixLinearNs830MatrixZmodMatrix
import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix MatrixLinearNs532 MatrixLinearNs830

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

theorem convex_measure_eq_of_matrix_zmod_lem_8 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular OrderDual.toDual)
    (h_step_hyp_98 : ∀ i, IsUnit (T i i)) {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => T *ᵥ F ω) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a F := by
  have key : ∀ d : ℕ, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => matrixZmodMatrixDef T (r + 1 - d) *ᵥ F ω) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a F := by
    intro d
    induction d with
    | zero =>
      congr 1
      funext ω
      ext i
      rw [matrix_linear_le_of_matrix_zmod_lem, if_neg (by have := i.isLt; omega)]
    | succ d ih =>
      by_cases hd : r + 1 ≤ d
      · rwa [show r + 1 - (d + 1) = r + 1 - d by omega]
      set m : Fin (r + 1) := ⟨r - d, by omega⟩ with hm
      have h_cont_hyp_126 : (m : ℕ) = r - d := rfl
      have hY : MatrixLinearNs1134 fun ω => matrixZmodMatrixDef T (r + 1 - d) *ᵥ F ω := matrix_linear_eq_of_matrix_det_lem_130 hF (det_prop_of_matrix_zmod_lem_2 hT h_step_hyp_98 _)
      set Y : towerBound → Fin (r + 1) → ZMod (p ^ n) := fun ω => matrixZmodMatrixDef T (r + 1 - d) *ᵥ F ω with h_step_hyp_54166
      have h_le_hyp_9088 : ∀ ω j, Y ω j = if r + 1 - d ≤ (j : ℕ) then (T *ᵥ F ω) j else F ω j :=
        fun ω j => matrix_linear_le_of_matrix_zmod_lem T _ (F ω) j
      set c : Fin (r + 1) → ZMod (p ^ n) := fun j => if (j : ℕ) < m then T m j else 0 with hc
      have abs_eq_lem_1044 : c m = 0 := show (if (m : ℕ) < m then T m m else 0) = 0 from if_neg (lt_irrefl _)
      have h_diff_on_diff_eventually_hyp : ∀ γ, c γ ≠ 0 → ∀ k, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m k μ ≤ a γ k μ := by
        intro γ hγ k μ hμ
        have h_step_hyp_26646 : (γ : ℕ) < m := by
          by_contra h
          exact hγ (show (if (γ : ℕ) < m then T m γ else 0) = 0 from if_neg h)
        exact matrix_linear_le_lem_672 matrix_eq_lem_2288 (Fin.le_def.2 h_step_hyp_26646.le) k μ hμ
      have step := sum_zmod_mem_lem_6 S ha m (h_step_hyp_98 m).unit c abs_eq_lem_1044 h_diff_on_diff_eventually_hyp Finset.univ Y hY
      rw [← ih, ← step]
      congr 1
      funext ω
      ext i
      by_cases hi : i = m
      · rw [hi, Function.update_self, matrix_linear_le_of_matrix_zmod_lem, if_pos (by omega), IsUnit.unit_spec,
          h_le_hyp_9088 ω m, if_neg (by omega)]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          abs_eq_lem_1044, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have h_ne_hyp_74 : (j : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [h_le_hyp_9088 ω j]
        simp only [hc]
        rcases Nat.lt_or_gt_of_ne h_ne_hyp_74 with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), zero_mul, hT (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 h)), zero_mul]
      · have hiv : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi, matrix_linear_le_of_matrix_zmod_lem, h_le_hyp_9088]
        split_ifs <;> first | rfl | omega
  have h0 : matrixZmodMatrixDef T (r + 1 - (r + 1)) = T := by
    ext i j
    simp [matrixZmodMatrixDef]
  simpa only [h0] using key (r + 1)

theorem convex_measure_eq_of_matrix_zmod_lem_6 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hra : IsConvexMeasureLePred114 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular id)
    (h_step_hyp_98 : ∀ i, IsUnit (T i i)) {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => T *ᵥ F ω) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a F := by
  have h_mem_hyp_3206 : MatrixLinearNs1134 fun ω => T *ᵥ F ω := matrix_linear_eq_of_matrix_det_lem_130 hF (det_prop_of_matrix_lem_48 hT h_step_hyp_98)
  have hT' : (T.submatrix Fin.rev Fin.rev).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : Fin.rev j < Fin.rev i :=
      Fin.rev_lt_iff.2 (by rw [Fin.rev_rev]; exact OrderDual.toDual_lt_toDual.1 hij)
    exact hT this
  have h := convex_measure_eq_of_matrix_zmod_lem_8 S (a := a ∘ Fin.rev) (fun i => ha _) (zmod_ne_zero_lem_96 hra) hT' (fun i => h_step_hyp_98 _)
    (matrix_linear_eq_of_zmod_lem_82 hF)
  rw [matrix_linear_eq_of_zmod_lem_80 S ha h_mem_hyp_3206, matrix_linear_eq_of_zmod_lem_80 S ha hF, ← h]
  congr 1
  funext ω
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp Fin.revPerm fun j => T (Fin.rev i) j * F ω j).symm

variable {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

private theorem matrix_det_zmod_eq_lem_8 {y a : AbsAbsStruct r} (hy : IsConvexMeasureEqPred56 n y) (ha : IsConvexMeasureEqPred56 n a) (hfy : ConvexMeasureNs1216 p y)
    (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {u v : Node2} (huv : Node2.IsSubmoduleIffPred p u ≠ Node2.IsSubmoduleIffPred p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      IsAbsZmodPropPred8 S n y Z v = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n y (fun ω => C *ᵥ Z ω) ∧
      IsAbsZmodPropPred8 S n a Z u = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) (fun ω => C *ᵥ Z ω) := by
  rcases v with _ | v <;> rcases u with _ | u
  · exact absurd rfl huv
  · obtain ⟨T₂, h1, val_fld_6406, h_step_hyp_62148⟩ := matrix_eq_lem_1828 r (u : ZMod (p ^ n))
    have h_mem_hyp_1758 := zmod_eq_lem_1144 IsConvexMeasureExistsPred82 (u : ZMod (p ^ n))
    refine ⟨(matrixDef_820 r (u : ZMod (p ^ n))).submatrix Fin.rev id,
      det_prop_of_matrix_lem_28 _ (by rw [poly_matrix_det_eq_lem]; exact isUnit_one), ?_, ?_⟩
    · show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (y ∘ Fin.rev) Z = _
      have e1 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (y ∘ Fin.rev) Z =
          AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (y ∘ Fin.rev) (fun ω => sumDef_528 (u : ZMod (p ^ n)) (Z ω)) := by
        conv_lhs => rw [show Z = fun ω => T₂ *ᵥ sumDef_528 (u : ZMod (p ^ n)) (Z ω) from
          funext fun ω => by simp only [sumDef_528, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
        exact convex_measure_eq_of_matrix_zmod_lem_6 S (a := y ∘ Fin.rev) (fun i => hy _) (prime_eq_lem_48 hfy) val_fld_6406 h_step_hyp_62148 h_mem_hyp_1758
      have h_step_hyp_19990 : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by simp
      rw [e1, matrix_linear_eq_of_zmod_lem_80 S (a := y ∘ Fin.rev) (fun i => hy _) h_mem_hyp_1758, h_step_hyp_19990]
      rfl
    · show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => sumDef_528 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [matrix_linear_eq_of_zmod_lem_80 S ha h_mem_hyp_1758]
      rfl
  · obtain ⟨T₂, h1, val_fld_6406, h_step_hyp_62148⟩ := matrix_eq_lem_1828 r (v : ZMod (p ^ n))
    refine ⟨matrixDef_820 r (v : ZMod (p ^ n)), by rw [poly_matrix_det_eq_lem]; exact isUnit_one, rfl, ?_⟩
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) Z = _
    conv_lhs => rw [show Z = fun ω => T₂ *ᵥ (matrixDef_820 r (v : ZMod (p ^ n)) *ᵥ Z ω) from
      funext fun ω => by rw [Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
    exact convex_measure_eq_of_matrix_zmod_lem_6 S (a := a ∘ Fin.rev) (fun i => ha _) (prime_eq_lem_48 matrix_eq_lem_2288) val_fld_6406 h_step_hyp_62148 (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)
  · have coeff_ne_zero_of_val_lem : ((u : ℤ) : ZMod p) ≠ (v : ZMod p) := fun h => huv (by simp only [Node2.IsSubmoduleIffPred, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, val_fld_5822, h_step_hyp_22696, val_fld_6406, h_step_hyp_62148⟩ :=
      matrix_det_eq_lem_22 r (u : ZMod (p ^ n)) (v : ZMod (p ^ n)) (prime_zmod_eq_lem_8 coeff_ne_zero_of_val_lem)
    have h_eq_hyp_8466 : MatrixLinearNs1134 fun ω => C *ᵥ Z ω := matrix_linear_eq_of_matrix_det_lem_130 IsConvexMeasureExistsPred82 hC
    refine ⟨C, hC, ?_, ?_⟩
    · show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n y (fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω)) = _
      simp only [sumDef_528, h1, ← Matrix.mulVec_mulVec]
      exact convex_measure_eq_of_matrix_zmod_lem_8 S hy hfy val_fld_5822 h_step_hyp_22696 h_eq_hyp_8466
    · show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => sumDef_528 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [matrix_linear_eq_of_zmod_lem_80 S ha (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)]
      have e : (fun ω => sumDef_528 (u : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
        funext ω
        rw [Matrix.mulVec_mulVec, ← h2]
        rfl
      rw [e]
      exact convex_measure_eq_of_matrix_zmod_lem_6 S (a := a ∘ Fin.rev) (fun i => ha _) (prime_eq_lem_48 matrix_eq_lem_2288) val_fld_6406 h_step_hyp_62148 h_eq_hyp_8466

theorem convex_measure_eq_of_zmod_lem_138 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hia : IsConvexMeasureLePred148 p a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {v v' : ℤ}
    (core_arithmetic_eq_lem_15176 : (v : ZMod p) = v') : zmodZmodDef_46 S n a Z v = zmodZmodDef_46 S n a Z v' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 core_arithmetic_eq_lem_15176
  have hQ := matrix_linear_prop_of_matrix_lem_224 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ∀ G : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 G →
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => matrixZmodMatrixDef_12 M *ᵥ G ω) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a G)
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j,
      fun G _ => by simp only [matrix_prime_zmod_eq_lem, Matrix.one_mulVec]⟩
    (fun M i y hM => convex_measure_eq_zero_lem_1130 S ha hia M i y hM) (k : ZMod (p ^ n))
  have h := hQ.2.2 _ (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 (v : ZMod (p ^ n)))
  rw [matrix_zmod_eq_lem_16] at h
  have hx : (p : ZMod (p ^ n)) * k + v = v' := by
    have : (v' : ℤ) = p * k + v := by linarith
    rw [this]
    push_cast
    ring
  unfold zmodZmodDef_46
  rw [← h]
  congr 1
  funext ω
  simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, hx]

theorem convex_measure_eq_lem_7518 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hc : ∀ i, a i = a 0) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) :
    IsAbsZmodPropPred8 S n a Z v = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a Z := by
  cases v with
  | none =>
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) Z = _
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [hc (Fin.rev i), hc i]
  | some v =>
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => matrixDef_820 r (v : ZMod (p ^ n)) *ᵥ Z ω) = _
    exact convex_measure_eq_of_matrix_zmod_lem_6 S ha (fun i j μ _ => by rw [hc i.castSucc, hc i.succ]) (det_lt_lem_18 r _).1
      (fun i => by rw [(det_lt_lem_18 r _).2 i]; exact isUnit_one) IsConvexMeasureExistsPred82

theorem convex_measure_eq_lem_7678 {y a : AbsAbsStruct r} (hy : IsConvexMeasureEqPred56 n y) (ha : IsConvexMeasureEqPred56 n a) (hfy : ConvexMeasureNs1216 p y)
    (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {u v : Node2} (huv : Node2.IsSubmoduleIffPred p u ≠ Node2.IsSubmoduleIffPred p v) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n y Z v) (IsAbsZmodPropPred8 S n a Z u) = primePrimeDef_12 p n y a := by
  obtain ⟨C, hC, h1, h2⟩ := matrix_det_zmod_eq_lem_8 S hy ha hfy matrix_eq_lem_2288 IsConvexMeasureExistsPred82 huv
  rw [h1, h2]
  exact AnalyticZeroFree.Cone.sum_eq_lem_664 S (B := a ∘ Fin.rev) hy (fun i => ha _) (matrix_linear_eq_of_matrix_det_lem_130 IsConvexMeasureExistsPred82 hC)

theorem matrix_det_zmod_eq_lem_14 {y a : AbsAbsStruct r} (hy : IsConvexMeasureEqPred56 n y) (ha : IsConvexMeasureEqPred56 n a) (hfy : ConvexMeasureNs1216 p y)
    (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {u v : Node2} (huv : Node2.IsSubmoduleIffPred p u ≠ Node2.IsSubmoduleIffPred p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      IsAbsZmodPropPred8 S n y Z v ⊞₂ IsAbsZmodPropPred8 S n a Z u = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (y + a ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
  obtain ⟨C, hC, h1, h2⟩ := matrix_det_zmod_eq_lem_8 S hy ha hfy matrix_eq_lem_2288 IsConvexMeasureExistsPred82 huv
  refine ⟨C, hC, ?_⟩
  rw [h1, h2]
  exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (B := a ∘ Fin.rev) hy (fun i => ha _) (matrix_linear_eq_of_matrix_det_lem_130 IsConvexMeasureExistsPred82 hC)).symm

theorem convex_measure_eq_lem_2354 {y : AbsAbsStruct r} (hy : IsConvexMeasureEqPred56 n y) (h_step_hyp_59334 : IsConvexMeasureLePred114 p y) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (s : ℤ) :
    zmodZmodDef_46 S n y Z s = zmodZmodDef_46 S n y Z 0 := by
  unfold zmodZmodDef_46
  have h0 : (fun ω => sumDef_528 ((0 : ℤ) : ZMod (p ^ n)) (Z ω)) = Z := by
    funext ω
    simp [sumDef_528, matrix_ne_lem_16]
  rw [h0]
  exact convex_measure_eq_of_matrix_zmod_lem_6 S hy h_step_hyp_59334 (det_lt_lem_18 r _).1 (fun i => by rw [(det_lt_lem_18 r _).2 i]; exact isUnit_one) IsConvexMeasureExistsPred82

theorem convex_measure_eq_lem_1360 {y a : AbsAbsStruct r} (hy : IsConvexMeasureEqPred56 n y) (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n y Z v) (IsAbsZmodPropPred8 S n a Z v) = primeSumPrimeDef p n y a := by
  cases v with
  | none =>
    show tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (y ∘ Fin.rev) Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) Z) = _
    rw [AnalyticZeroFree.Cone.sum_eq_lem_664 S (A := y ∘ Fin.rev) (B := a ∘ Fin.rev) (fun i => hy _) (fun i => ha _) IsConvexMeasureExistsPred82]
    exact Equiv.sum_comp Fin.revPerm fun i => AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (y i) (a i)
  | some v => exact AnalyticZeroFree.Cone.sum_eq_lem_664 S hy ha (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)

theorem convex_measure_eq_lem_5826 {a b : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) :
    IsAbsZmodPropPred8 S n (a + b) Z v = IsAbsZmodPropPred8 S n a Z v ⊞₂ IsAbsZmodPropPred8 S n b Z v := by
  cases v with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (A := a ∘ Fin.rev) (B := b ∘ Fin.rev) (fun i => ha _) (fun i => hb _) IsConvexMeasureExistsPred82
  | some v => exact AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S ha hb (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)

theorem convex_measure_eq_lem_6202 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (t : ℝ≥0) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) :
    IsAbsZmodPropPred8 S n (t • a) Z v = t • IsAbsZmodPropPred8 S n a Z v := by
  cases v with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S (A := a ∘ Fin.rev) (fun i => ha _) t IsConvexMeasureExistsPred82
  | some v => exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S ha t (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)

theorem abs_eq_lem_228 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) : ConvexMeasureConeNs2 Z (IsAbsZmodPropPred8 S n a Z v) := by
  cases v with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S (A := a ∘ Fin.rev) (fun i => ha _) IsConvexMeasureExistsPred82
  | some v =>
    exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S ha (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 (v : ZMod (p ^ n)))).mono
      (CoreArithmeticNs3634.convex_measure_exists_lem_434 (sumDef_528 (v : ZMod (p ^ n))) Z)

theorem abs_eq_lem_548 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) : ConvexMeasureConeNs14 (IsAbsZmodPropPred8 S n a Z v) := by
  cases v with
  | none => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S (A := a ∘ Fin.rev) fun i => ha _).coreArithmeticDef_824 Z IsConvexMeasureExistsPred82
  | some v => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).coreArithmeticDef_824 _ (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)

theorem convex_measure_le_lem_772 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) {u : W.M.F} (hu : ConvexMeasureNs956 u) :
    0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n a Z v) u := by
  cases v with
  | none => exact matrix_linear_le_of_zmod_lem_4 S (A := a ∘ Fin.rev) (fun i => ha _) IsConvexMeasureExistsPred82 hu
  | some v => exact matrix_linear_le_of_zmod_lem_4 S ha (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _) hu

theorem convex_measure_le_lem_3446 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) (B : WittSubspaceNs122) :
    -sumPrimeDef_8 p n a ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n a Z v) (B.mvpoly_poly_eq_lem_14 W) := by
  cases v with
  | none =>
    have h := AnalyticZeroFree.Cone.sum_le_lem_228 S (A := a ∘ Fin.rev) (fun i => ha _) IsConvexMeasureExistsPred82 B
    have hm : ∑ α, AnalyticZeroFree.Cone.mass_2 p n ((a ∘ Fin.rev) α) = sumPrimeDef_8 p n a :=
      Equiv.sum_comp Fin.revPerm fun i => AnalyticZeroFree.Cone.mass_2 p n (a i)
    rw [hm] at h
    exact h
  | some v => exact AnalyticZeroFree.Cone.sum_le_lem_228 S ha (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _) B

theorem convex_measure_eq_of_zmod_lem_348 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {g : convexMeasureDef_312} {v : ℤ}
    (hg : convex_measure_eq_lem_1760 g Z = fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω)) (s : ℤ) :
    g • zmodZmodDef_46 S n a Z s = zmodZmodDef_46 S n a Z (s + v) := by
  unfold zmodZmodDef_46
  rw [(AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).eqv g _ (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)]
  congr 1
  funext ω
  show sumDef_528 (s : ZMod (p ^ n)) (convex_measure_eq_lem_1760 g Z ω) = _
  simp only [hg, sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, Int.cast_add]

end ArtinDedekindLSeries.ConvexMeasureNs188
