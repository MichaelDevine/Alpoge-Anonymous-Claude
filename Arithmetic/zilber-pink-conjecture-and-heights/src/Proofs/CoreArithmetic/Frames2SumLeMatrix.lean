import Proofs.CoreArithmetic.Frames2CoreArithmeticNs260

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace CoreArithmeticNs260

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

theorem sum_le_of_matrix_zmod_lem (rule : MatrixSumZmodStruct8 ζ ξ κ) {l : ℝ≥0} (one : MatrixSumZmodStruct6 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (hZ' : MatrixLinearNs1134 fun ω α => Z' α ω) (hw : IsFrame w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have IsAbsEventuallyPred18 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have coeff_ne_zero_of_val_lem : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne coeff_ne_zero_of_val_lem 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IsFrame (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ IsConvexMeasureExistsPred82 hw IsAbsEventuallyPred18, rule.sub Z' w i _ hZ' hw IsAbsEventuallyPred18, restrict]
  exact one Z Z' _ x.2 IsConvexMeasureExistsPred82 hZ' frame

theorem abelian_heights_eq_zero_lem_126 (rule : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (hY : MatrixLinearNs1134 fun ω α => Y α ω) (hw : IsFrame w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem integral_le_lem (rule : MatrixSumZmodStruct8 ζ ξ κ) {l : ℝ≥0} (one : MatrixSumZmodStruct6 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (a : σ × Fin n → ℝ≥0)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (hZ' : MatrixLinearNs1134 fun ω α => Z' α ω) (hw : IsFrame w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, abelian_heights_eq_zero_lem_126 rule Z w IsConvexMeasureExistsPred82 hw, abelian_heights_eq_zero_lem_126 rule Z' w hZ' hw, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ IsConvexMeasureExistsPred82 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ IsConvexMeasureExistsPred82 hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (sum_le_of_matrix_zmod_lem rule one Z Z' w IsConvexMeasureExistsPred82 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end CoreArithmeticNs260

theorem core_arithmetic_eq_lem_658 : CoreArithmeticNs260 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a IsConvexMeasureExistsPred82 hZ' hw
  exact CoreArithmeticNs260.integral_le_lem rule one Z Z' w a IsConvexMeasureExistsPred82 hZ' hw

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
