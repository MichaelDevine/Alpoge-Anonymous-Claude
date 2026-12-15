module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart25

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs328
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section h_step_hyp_9000
variable {X X' : IsMultiplicativeSpectrumPoint A σ} {t : X.AbelianHeightsNs14 Unit} {t' : X'.AbelianHeightsNs14 Unit}

def convexMeasureDef_624 (v : ρ → ℤ) (t : X.AbelianHeightsNs14 Unit) : X.AbelianHeightsNs14 ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem matrix_eq_lem_116 (v : ρ → ℤ) (t : X.AbelianHeightsNs14 Unit) : convexMeasureDef_624 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [convexMeasureDef_624, Matrix.mul_apply]

omit [Fintype ρ] in
theorem ConvexMeasureCalculusNs2.convexMeasureDef_624 (h : ConvexMeasureCalculusNs2 a X' t' X t) (v : ρ → ℤ) : ConvexMeasureCalculusNs2 a X' (convexMeasureDef_624 v t') X (convexMeasureDef_624 v t) := by
  simpa only [matrix_eq_lem_116] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem TensorLiouvilleNs168.convexMeasureDef_624 (h : TensorLiouvilleNs168 σ a t) (v : ρ → ℤ) : TensorLiouvilleNs168 σ a (convexMeasureDef_624 v t) := by
  simpa only [matrix_eq_lem_116, zero_add] using (tensor_liouville_eq_of_matrix_lem_26 (of fun j (_ : Unit) => (v j : ℚ))).mul (tensor_liouville_eq_lem_348 σ _) h

theorem convex_measure_prop_lem_1366 (v : ρ → ℤ) (φ : ℝ) :
    ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (convexMeasureDef_624 (X := IsMultiplicativeSpectrumPoint.top A σ Unit) v (matrixDef_846 σ Unit φ)) (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) := by
  refine ⟨_, tensor_liouville_eq_of_matrix_lem_26 (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨submodule_iff_lem_4 _, ?_⟩⟩
  rw [matrix_eq_lem_116, core_arithmetic_eq_lem_24950, convex_measure_eq_lem_6260, convex_measure_eq_lem_6260, _root_.map_smul]

theorem convex_measure_prop_lem_1286 [DecidableEq ρ] {φ : ℝ} {s : X.AbelianHeightsNs14 ρ} (h : ∀ j, ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.top A σ Unit)
    (convexMeasureDef_624 (X := IsMultiplicativeSpectrumPoint.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixDef_846 σ Unit φ)) X s) :
    ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) X s := by
  let col (j : ρ) := convexMeasureDef_624 (X := IsMultiplicativeSpectrumPoint.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixDef_846 σ Unit φ)
  have one : ∀ j, ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ ρ) (fun J => col j J * IsCoreArithmeticExistsPred526 ℚ fun _ : Unit => j) (IsMultiplicativeSpectrumPoint.top A σ Unit) (col j) :=
    fun j => .convex_measure_prop_lem_50 (fun _ _ => j) fun J x _ => ⟨submodule_iff_lem_4 _, by rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_7196]⟩
  have sum := ConvexMeasureCalculusNs2.core_arithmetic_prop_lem_8 Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, convexMeasureDef_624, matrixDef_846, IsCoreArithmeticExistsPred526, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end h_step_hyp_9000

variable {X : κ → IsMultiplicativeSpectrumPoint A σ} {X' : κ' → IsMultiplicativeSpectrumPoint A σ} {t : ∀ i, (X i).AbelianHeightsNs14 Unit} {t' : ∀ i, (X' i).AbelianHeightsNs14 Unit}

def lin_indep_exists_lem (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AbelianHeightsNs14 Unit) : (IsMultiplicativeSpectrumPoint.matrixDetDef X).AbelianHeightsNs14 ρ := det_ne_zero_of_lin_indep_lem fun i => convexMeasureDef_624 (v · i) (t i)
abbrev IsMatrixEqPred18 (ρ : Type) [Fintype ρ] (X : κ → IsMultiplicativeSpectrumPoint A σ) : IsMultiplicativeSpectrumPoint A σ := (IsMultiplicativeSpectrumPoint.matrixDetDef X).sum_eq_lem_52 (IsMultiplicativeSpectrumPoint.top A σ ρ)
def coreArithmeticDef_804 (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AbelianHeightsNs14 Unit) : (IsMatrixEqPred18 ρ X).AbelianHeightsNs14 ρ :=
  fun J => fromCols (lin_indep_exists_lem v t J) (matrixDef_846 σ ρ φ J)

theorem convex_measure_iff_lem_242 {J : ℕ} {x} :
    x ∈ ((IsMatrixEqPred18 ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (submodule_iff_lem_4 _)).trans IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2

theorem matrix_eq_lem_342 (φ : ℝ) (v : Matrix ρ κ ℤ) : ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.matrixDetDef X) (lin_indep_exists_lem v t) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) :=
  .convex_measure_eq_lem_22 _ (IsMultiplicativeSpectrumPoint.top A σ ρ) _ _
theorem matrix_eq_lem_890 (φ : ℝ) (v : Matrix ρ κ ℤ) : ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) :=
  .convex_measure_eq_lem_138 _ (IsMultiplicativeSpectrumPoint.top A σ ρ) _ _
theorem convex_measure_prop_of_matrix_lem_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    ConvexMeasureCalculusNs2 0 (X i) (convexMeasureDef_624 (v · i) (t i)) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) :=
  (ConvexMeasureCalculusNs2.IsTensorLiouvilleEqPred10 X (fun i => convexMeasureDef_624 (v · i) (t i)) i).trans (matrix_eq_lem_342 φ v)
theorem matrix_eq_lem_2688 (φ : ℝ) (v : Matrix ρ κ ℤ) : Full (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) := (matrix_eq_lem_890 φ v).coreArithmeticDef_8 (tendsto_card_eq_lem_8 φ)

theorem convex_measure_prop_of_matrix_lem_32 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : IsMultiplicativeSpectrumPoint A σ} {s : Y.AbelianHeightsNs14 ρ}
    (h : ∀ i, ConvexMeasureCalculusNs2 a (X i) (convexMeasureDef_624 (v · i) (t i)) Y s) (h' : ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) Y s) :
    ConvexMeasureCalculusNs2 a (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) Y s :=
  (ConvexMeasureCalculusNs2.matrixDetDef h).sum_eq_lem_52 h'

theorem convex_measure_prop_of_matrix_lem_6 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, TensorLiouvilleNs168 σ c (t i)) (hc : -c ≤ φ) :
    ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ (-c)) :=
  convex_measure_prop_of_matrix_lem_32 (fun i => ((h i).convexMeasureDef_624 _).tendsto_eq_lem_446) ((convex_measure_eq_lem_836 _ _).mono (by linarith))

theorem convex_measure_prop_of_matrix_lem_22 {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → ConvexMeasureCalculusNs2 a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    ConvexMeasureCalculusNs2 a (IsMatrixEqPred18 ρ X') (coreArithmeticDef_804 φ' (v * q) t') (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) := by
  refine convex_measure_prop_of_matrix_lem_32 (fun i' => ?_) (((convex_measure_eq_lem_836 φ φ').mono hφ).trans (matrix_eq_lem_890 φ v))
  have term : ∀ i, ConvexMeasureCalculusNs2 a (X' i') (fun J => (q i i' : ℚ) • convexMeasureDef_624 (v · i) (t' i') J) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using ConvexMeasureCalculusNs2.mvpoly_poly_eq_lem_20
    · have := (ConvexMeasureCalculusNs2.matrix_linear_prop_of_matrix_det_lem_2 (tensor_liouville_eq_lem_840 σ (q i i')) fun _ => rfl).trans' ((h i i' hq).convexMeasureDef_624 (v · i))
      rw [zero_add] at this
      exact this.trans (convex_measure_prop_of_matrix_lem_2 φ v i)
  convert ConvexMeasureCalculusNs2.core_arithmetic_prop_lem_8 Finset.univ term using 2 with J
  ext j k
  simp [convexMeasureDef_624, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem convex_measure_eq_of_matrix_lem_18 [DecidableEq ρ] {X : κ ⊕ ρ → IsMultiplicativeSpectrumPoint A σ} {t : ∀ i, (X i).AbelianHeightsNs14 Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, ConvexMeasureCalculusNs2 0 (X (.inr j)) (t (.inr j)) (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ))
    (h' : ∀ j, ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ' (fromCols v 1) t) (IsMatrixEqPred18 ρ fun i => X (.inl i)) (coreArithmeticDef_804 φ v fun i => t (.inl i)) ∧
    ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ fun i => X (.inl i)) (coreArithmeticDef_804 φ v fun i => t (.inl i)) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ' (fromCols v 1) t) := by
  refine ⟨convex_measure_prop_of_matrix_lem_32 ?_ (((convex_measure_eq_lem_836 φ φ').mono (by linarith)).trans (matrix_eq_lem_890 φ v)),
    convex_measure_prop_of_matrix_lem_32 (fun i => convex_measure_prop_of_matrix_lem_2 φ' (fromCols v 1) (.inl i))
      (convex_measure_prop_lem_1286 fun j => ((h' j).convexMeasureDef_624 _).trans (convex_measure_prop_of_matrix_lem_2 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact convex_measure_prop_of_matrix_lem_2 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).convexMeasureDef_624 _).trans (convex_measure_prop_lem_1366 _ φ)).trans (matrix_eq_lem_890 φ v)

theorem convex_measure_prop_of_matrix_det_lem_6 (d : ConvexMeasureNs62 A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    TensorLiouvilleNs120 σ (convex_measure_eq_lem_7024 d (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ (p * v) t)) (convex_measure_eq_lem_7024 d (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t)) := by
  have le : ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ (p * v) t) (IsMatrixEqPred18 ρ X) fun J => matrixMatrixDef_262 ℚ p * coreArithmeticDef_804 φ v t J := by
    refine convex_measure_prop_of_matrix_lem_32 (fun i => .trans (.core_arithmetic_eq_lem_216 fun J => ?_) ((convex_measure_prop_of_matrix_lem_2 φ v i).mul fun _ => matrixMatrixDef_262 ℚ p))
      (.trans ⟨_, tensor_liouville_eq_of_matrix_lem_26 (matrixMatrixDef_262 ℚ p'), .of_forall fun J x _ => ⟨submodule_iff_lem_4 _, ?_⟩⟩
        ((matrix_eq_lem_890 φ v).mul fun _ => matrixMatrixDef_262 ℚ p))
    · ext j k
      simp [convexMeasureDef_624, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : matrixMatrixDef_262 ℚ p * matrixMatrixDef_262 ℚ p' = 1 := by
        rw [matrixMatrixDef_262, matrixMatrixDef_262, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [core_arithmetic_eq_lem_24950, convex_measure_eq_lem_6260, convex_measure_eq_lem_6260, _root_.map_smul, core_arithmetic_eq_lem_6568, this, core_arithmetic_eq_lem_248]
  have matrix_linear_eq_lem_7476 : (matrixMatrixDef_262 ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.convex_measure_eq_lem_5796 d (matrix_eq_lem_2688 φ _)).trans fun ε hε => ?_
  filter_upwards [matrix_eq_lem_2688 (t := t) φ v, tensor_liouville_eventually_lem_6 σ 0 hε] with J full matrix_eq_zero_lem_168
  rw [convex_measure_eq_lem_7024, d.det_log_eq_of_matrix_lem_4 ((IsMatrixEqPred18 ρ X).word J) full (matrix_linear_eq_lem_7476 ▸ one_ne_zero), matrix_linear_eq_lem_7476]
  simpa [convex_measure_eq_lem_7024] using matrix_eq_zero_lem_168

theorem convex_measure_eq_of_matrix_lem_66 (d : ConvexMeasureNs62 A) {X : κ ⊕ κ' → IsMultiplicativeSpectrumPoint A σ} (t : ∀ i, (X i).AbelianHeightsNs14 Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    convex_measure_eq_lem_7024 d (IsMatrixEqPred18 (ρ ⊕ ρ') X) (coreArithmeticDef_804 φ (fromBlocks v w 0 v') t) J =
      convex_measure_eq_lem_7024 d ((IsMatrixEqPred18 ρ fun i => X (.inl i)).sum_eq_lem_52 (IsMatrixEqPred18 ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (coreArithmeticDef_804 φ v (fun i => t (.inl i)) J) (fromCols (lin_indep_exists_lem w (fun i => t (.inr i)) J) 0) 0
          (coreArithmeticDef_804 φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine convex_measure_eq_of_matrix_lem_10 d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (IsMultiplicativeSpectrumPoint.word _ J) (fun x => ?_) ?_
  · refine convex_measure_iff_lem_242.trans (Sum.forall.trans (matrix_linear_iff_lem_678.trans ?_).symm)
    exact and_congr (convex_measure_iff_lem_242 (X := fun i => X (.inl i))) (convex_measure_iff_lem_242 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [coreArithmeticDef_804, lin_indep_exists_lem, det_ne_zero_of_lin_indep_lem, convexMeasureDef_624, convex_measure_eq_lem_6826]

end ConvexMeasureNs328
end PlacedTensorLiouville
