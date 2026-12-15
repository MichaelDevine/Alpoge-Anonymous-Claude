import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceNs796

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs176

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem witt_subspace_prop_of_matrix_lem_24 {A : Type} (t : WittSubspaceNs46 p) {w : Matrix Bool A (WittSubspaceNs46 p)} (hw : IsFrame w) :
    IsFrame (matrixMatrixDef_24 t w) := by
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixMatrixDef_24 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixMatrixDef_24, matrixMatrixDef_234, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have IsSubmoduleMatrixMatrixIffPred := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := IsSubmoduleMatrixMatrixIffPred false
  have h1 := IsSubmoduleMatrixMatrixIffPred true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem witt_subspace_le_lem_638 {n : ℕ} (j : Fin n) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold core_arithmetic_eq_of_matrix_lem_476 wittSubspaceDef_758
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem witt_subspace_le_lem_524 {n : ℕ} (j : Fin n) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold core_arithmetic_eq_of_matrix_lem_476 wittSubspaceDef_758
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [coeff_ne_zero_of_val_lem]

theorem witt_subspace_eq_lem_1444 {n : ℕ} (j : Fin n) :
    IsConvexMeasureLePred8 (fun i => wittSubspaceDef_758 j (false, i)) fun i => wittSubspaceDef_758 j (true, i) := by
  intro l
  rw [witt_subspace_le_lem_638, witt_subspace_le_lem_638, witt_subspace_le_lem_524]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem witt_subspace_eq_lem_2442 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (false, i)) - Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (true, i)) = κ := by
  have hX : Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Heights.mass_2 wittSubspaceDef_758
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (true, i)) = (j : ℕ) * κ := by
    unfold Heights.mass_2 wittSubspaceDef_758
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [coeff_ne_zero_of_val_lem]
  rw [hX, hY]; ring

theorem witt_subspace_eq_of_matrix_zmod_lem_2 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittSubspaceNs46 p)} (j : Fin n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w) (hw' : IsFrame w') :
    norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) = norm_integral_eq_of_measurable_lem (ξ Z w' (wittSubspaceDef_758 j)) := by
  have h := hR.gram Z w (wittSubspaceDef_758 j) (wittSubspaceDef_758 j) IsConvexMeasureExistsPred82 hw
  have h' := hR.gram Z w' (wittSubspaceDef_758 j) (wittSubspaceDef_758 j) IsConvexMeasureExistsPred82 hw'
  rw [CoreArithmeticNs2318.convex_measure_eq_zero_lem_266] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

theorem witt_subspace_eq_lem_1684 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm_integral_eq_of_measurable_lem x := by
  have h := CoreArithmeticNs3666.abs_eq_fld c 1 x
  rw [one_smul] at h
  rw [h, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end WittSubspaceNs176

open WittSubspaceNs176 in
theorem inj_eq_lem_124 : WittSubspaceNs176 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s IsConvexMeasureExistsPred82 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (wittSubspaceDef_758 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j)) s IsConvexMeasureExistsPred82 hw inj
    (fun _ => witt_subspace_eq_lem_1444 j) hN hs
  have core_arithmetic_eq_lem_8050 : ∀ t : WittSubspaceNs46 p, norm_integral_eq_of_measurable_lem (ξ Z (matrixMatrixDef_24 t w) (wittSubspaceDef_758 j)) = norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) :=
    fun t => witt_subspace_eq_of_matrix_zmod_lem_2 hR Z j IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_24 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, witt_subspace_eq_lem_2442]
  change _ = ∑ v, norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) * (norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) -
    dist (c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j)) (ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j))) - κ
  simp only [witt_subspace_eq_lem_1684 (hc _), core_arithmetic_eq_lem_8050, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
