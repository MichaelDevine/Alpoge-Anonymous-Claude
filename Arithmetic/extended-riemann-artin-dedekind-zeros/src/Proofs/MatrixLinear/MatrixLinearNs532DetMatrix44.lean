module
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

theorem det_prop_of_matrix_lem_44 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular OrderDual.toDual) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem det_prop_of_matrix_lem_48 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular id) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem matrix_linear_eq_of_matrix_det_lem_130 {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hC : IsUnit C.det) :
    MatrixLinearNs1134 fun ω => C *ᵥ F ω := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => C *ᵥ x
      invFun := fun x => C⁻¹ *ᵥ x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
  exact hF.comp (convex_measure_eq_lem_4216 e)

theorem matrix_linear_eq_of_zmod_lem_82 {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    MatrixLinearNs1134 fun ω => F ω ∘ Fin.rev := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => x ∘ Fin.rev
      invFun := fun x => x ∘ Fin.rev
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact hF.comp (convex_measure_eq_lem_4216 e)

theorem convex_measure_eq_lem_5760 {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) (α : Fin (r + 1)) :
    MatrixLinearNs1134 fun ω => F ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α

theorem zmod_eq_lem_1144 {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (s : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω => sumDef_528 s (Z ω) :=
  matrix_linear_eq_of_matrix_det_lem_130 IsConvexMeasureExistsPred82 (by rw [poly_matrix_det_eq_lem]; exact isUnit_one)

theorem matrix_linear_eq_of_zmod_lem_80 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) {Y : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (hY : MatrixLinearNs1134 Y) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a Y = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) fun ω => Y ω ∘ Fin.rev := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α ω => Y ω α) hY
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm]
  rw [h_step_hyp_57356.core_arithmetic_eq_lem_5520 _ fun i _ => hmem _ _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (ha _))]
  rfl

theorem matrix_linear_eq_lem_5586 {R : Type*} [CommRing R] {α γ : Fin (r + 1)} (h : α ≠ γ) (x : R)
    (v : Fin (r + 1) → R) : transvection α γ x *ᵥ v = Function.update v α (v α + x * v γ) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext k
  by_cases hk : k = α
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

omit [Fact p.Prime] in
theorem matrix_linear_le_lem_672 {a : AbsAbsStruct r} (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ matrix_linear_eq_lem_80 p, a m k μ ≤ a j k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a m k μ = a i.succ k μ := by rw [h1]
      _ ≤ a i.castSucc k μ := matrix_eq_lem_2288 i k μ hμ
      _ ≤ a j k μ := ih h2 (by simp [i]; omega) μ hμ

omit [Fact p.Prime] in
theorem prime_eq_lem_48 {a : AbsAbsStruct r} (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) : IsConvexMeasureLePred114 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact matrix_eq_lem_2288 (Fin.rev i) j μ hμ

omit [Fact p.Prime] in
theorem zmod_ne_zero_lem_96 {a : AbsAbsStruct r} (hra : IsConvexMeasureLePred114 p a) : ConvexMeasureNs1216 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hra (Fin.rev i) j μ hμ

theorem sum_zmod_mem_lem_6 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (α : Fin (r + 1)) (β : (ZMod (p ^ n))ˣ)
    (c : Fin (r + 1) → ZMod (p ^ n)) (h_step_hyp_51656 : c α = 0)
    (hc : ∀ γ, c γ ≠ 0 → ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α m μ ≤ a γ m μ) :
    ∀ (s : Finset (Fin (r + 1))) (G : towerBound → Fin (r + 1) → ZMod (p ^ n)), MatrixLinearNs1134 G →
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => Function.update (G ω) α (β * G ω α + ∑ γ ∈ s, c γ * G ω γ)) =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a G := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G hG
    simp only [Finset.sum_empty, add_zero]
    unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    refine convex_measure_eq_lem_5068 fun j _ => ?_
    by_cases hj : j = α
    · subst hj
      simp only [Function.update_self]
      exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_574 S (ha j) β (convex_measure_eq_lem_5760 hG j)
    · simp only [Function.update_of_ne hj]
  | insert γ s hγs ih =>
    intro G hG
    simp only [Finset.sum_insert hγs]
    by_cases h_lt_hyp_1422 : c γ = 0
    · simp only [h_lt_hyp_1422, zero_mul, zero_add]
      exact ih G hG
    have hαγ : α ≠ γ := fun h => h_lt_hyp_1422 (h ▸ h_step_hyp_51656)
    set χ : ZMod (p ^ n) := (↑β⁻¹ : ZMod (p ^ n)) * c γ with hχ
    have hG' : MatrixLinearNs1134 fun ω => Function.update (G ω) α (G ω α + χ * G ω γ) := by
      have := matrix_linear_eq_of_matrix_det_lem_130 hG (C := transvection α γ χ) (by rw [show (transvection α γ χ).det = 1 from Matrix.det_transvection_of_ne α γ hαγ χ]; exact isUnit_one)
      simpa only [matrix_linear_eq_lem_5586 hαγ] using this
    have h_coeff_eq_hyp_48 := AnalyticZeroFree.Cone.zmod_eq_lem_790 S ha hαγ 0 (fun m μ hμ => by simpa using hc γ h_lt_hyp_1422 m μ hμ) 1 χ hG
    simp only [Units.val_one, one_mul, Fin.val_zero, pow_zero] at h_coeff_eq_hyp_48
    rw [← h_coeff_eq_hyp_48, ← ih _ hG']
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hs : ∑ j ∈ s, c j * Function.update (G ω) α (G ω α + χ * G ω γ) j = ∑ j ∈ s, c j * G ω j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = α
      · subst hj
        simp [h_step_hyp_51656]
      · rw [Function.update_of_ne hj]
    rw [hs, hχ, mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_assoc]

def matrixZmodMatrixDef (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i => if k ≤ (i : ℕ) then T i else (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) i

omit [Fact p.Prime] in
theorem matrix_linear_le_of_matrix_zmod_lem (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ)
    (v : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    (matrixZmodMatrixDef T k *ᵥ v) i = if k ≤ (i : ℕ) then (T *ᵥ v) i else v i := by
  by_cases hk : k ≤ (i : ℕ)
  · simp only [Matrix.mulVec, matrixZmodMatrixDef, Matrix.of_apply, if_pos hk]
  · simp only [Matrix.mulVec, matrixZmodMatrixDef, Matrix.of_apply, if_neg hk]
    exact congrFun (Matrix.one_mulVec v) i

omit [Fact p.Prime] in
theorem det_prop_of_matrix_zmod_lem_2 {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))}
    (hT : T.BlockTriangular OrderDual.toDual) (h_step_hyp_98 : ∀ i, IsUnit (T i i)) (k : ℕ) :
    IsUnit (matrixZmodMatrixDef T k).det := by
  refine det_prop_of_matrix_lem_44 (fun i j hij => ?_) fun i => ?_
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrixZmodMatrixDef, Matrix.of_apply, if_pos hk]
      exact hT hij
    · simp only [matrixZmodMatrixDef, Matrix.of_apply, if_neg hk]
      exact Matrix.one_apply_ne fun h => by subst h; exact lt_irrefl _ hij
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrixZmodMatrixDef, Matrix.of_apply, if_pos hk]
      exact h_step_hyp_98 i
    · simp only [matrixZmodMatrixDef, Matrix.of_apply, if_neg hk, Matrix.one_apply_eq]
      exact isUnit_one

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532
