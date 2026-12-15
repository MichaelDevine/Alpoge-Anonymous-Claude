module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart69

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs328
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
  [Fintype κ'] {a : ℝ}

section h_step_hyp_9000
variable {X X' : IsMultiplicativeSpectrumPoint A σ} {t : X.AbelianHeightsNs14 Unit} {t' : X'.AbelianHeightsNs14 Unit}

def convexMeasureDef_624 (v : ρ → ℤ) (t : X.AbelianHeightsNs14 Unit) : X.AbelianHeightsNs14 ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem matrix_eq_lem_116 (v : ρ → ℤ) (t : X.AbelianHeightsNs14 Unit) :
    convexMeasureDef_624 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  funext J; ext j i; simp [convexMeasureDef_624, Matrix.mul_apply]

omit [Fintype ρ] in
theorem ConvexMeasureCalculusNs2.convexMeasureDef_624 (h : ConvexMeasureCalculusNs2 a X' t' X t) (v : ρ → ℤ) : ConvexMeasureCalculusNs2 a X' (convexMeasureDef_624 v t') X (convexMeasureDef_624 v t) := by
  rw [matrix_eq_lem_116, matrix_eq_lem_116]; exact h.mul _

theorem TensorLiouvilleNs168.convexMeasureDef_624 (h : TensorLiouvilleNs168 σ a t) (v : ρ → ℤ) : TensorLiouvilleNs168 σ a (convexMeasureDef_624 v t) := by
  rw [matrix_eq_lem_116]; exact (TensorLiouvilleNs168.mul (by simpa using tensor_liouville_eq_lem_348 σ 1) (tensor_liouville_eq_of_matrix_lem_26 _) h).mono (by simp)

theorem convex_measure_prop_lem_1286 [DecidableEq ρ] {φ : ℝ} {s : X.AbelianHeightsNs14 ρ} (h : ∀ j, ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.top A σ Unit)
    (convexMeasureDef_624 (X := IsMultiplicativeSpectrumPoint.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixDef_846 σ Unit φ)) X s) :
    ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) X s := by
  refine zero_add a ▸ (ConvexMeasureCalculusNs2.convex_measure_prop_lem_50 (X := IsMultiplicativeSpectrumPoint.matrixDetDef fun _ : ρ => IsMultiplicativeSpectrumPoint.top A σ Unit) (fun _ => Sigma.fst)
    fun J x _ => ⟨IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2.2 fun _ => submodule_iff_lem_4 _, ?_⟩).trans' (ConvexMeasureCalculusNs2.matrixDetDef h)
  funext k
  simp [matrix_sum_iff_lem_12, det_ne_zero_of_lin_indep_lem, convexMeasureDef_624, convex_measure_eq_lem_6826, Matrix.one_apply, Fintype.sum_sigma, ite_smul]

end h_step_hyp_9000

theorem convex_measure_prop_lem_1366 (v : ρ → ℤ) (φ : ℝ) :
    ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (convexMeasureDef_624 (X := IsMultiplicativeSpectrumPoint.top A σ Unit) v (matrixDef_846 σ Unit φ)) (IsMultiplicativeSpectrumPoint.top A σ ρ)
      (matrixDef_846 σ ρ φ) := by
  refine ⟨_, tensor_liouville_eq_of_matrix_lem_26 (σ := σ) (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ =>
    ⟨submodule_iff_lem_4 _, ?_⟩⟩
  rw [convex_measure_eq_lem_6260]; funext k; simp [matrix_sum_iff_lem_12, convexMeasureDef_624, convex_measure_eq_lem_6826, mul_smul, smul_comm _ (IsExpLePred34 _ _)]

variable {X : κ → IsMultiplicativeSpectrumPoint A σ} {X' : κ' → IsMultiplicativeSpectrumPoint A σ} {t : ∀ i, (X i).AbelianHeightsNs14 Unit} {t' : ∀ i, (X' i).AbelianHeightsNs14 Unit}

def lin_indep_exists_lem (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AbelianHeightsNs14 Unit) : (IsMultiplicativeSpectrumPoint.matrixDetDef X).AbelianHeightsNs14 ρ :=
  det_ne_zero_of_lin_indep_lem fun i => convexMeasureDef_624 (v · i) (t i)
abbrev IsMatrixEqPred18 (ρ : Type) [Fintype ρ] (X : κ → IsMultiplicativeSpectrumPoint A σ) : IsMultiplicativeSpectrumPoint A σ := (IsMultiplicativeSpectrumPoint.matrixDetDef X).sum_eq_lem_52 (IsMultiplicativeSpectrumPoint.top A σ ρ)
def coreArithmeticDef_804 (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AbelianHeightsNs14 Unit) : (IsMatrixEqPred18 ρ X).AbelianHeightsNs14 ρ :=
  fun J => fromCols (lin_indep_exists_lem v t J) (matrixDef_846 σ ρ φ J)

theorem convex_measure_iff_lem_242 {J : ℕ} {x} :
    x ∈ ((IsMatrixEqPred18 ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  matrix_linear_iff_lem_678.trans ((and_iff_left (submodule_iff_lem_4 _)).trans IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2)

theorem matrix_eq_lem_342 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.matrixDetDef X) (lin_indep_exists_lem v t) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) := ConvexMeasureCalculusNs2.convex_measure_eq_lem_22 _ _ _ _

theorem matrix_eq_lem_890 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) := ConvexMeasureCalculusNs2.convex_measure_eq_lem_138 _ _ _ _

theorem convex_measure_prop_of_matrix_lem_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    ConvexMeasureCalculusNs2 0 (X i) (convexMeasureDef_624 (v · i) (t i)) (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) :=
  (ConvexMeasureCalculusNs2.IsTensorLiouvilleEqPred10 X _ i).trans (matrix_eq_lem_342 φ v)

theorem matrix_eq_lem_2688 (φ : ℝ) (v : Matrix ρ κ ℤ) : Full (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) :=
  (matrix_eq_lem_890 φ v).coreArithmeticDef_8 (tendsto_card_eq_lem_8 φ)

theorem convex_measure_prop_of_matrix_lem_32 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : IsMultiplicativeSpectrumPoint A σ} {s : Y.AbelianHeightsNs14 ρ}
    (h : ∀ i, ConvexMeasureCalculusNs2 a (X i) (convexMeasureDef_624 (v · i) (t i)) Y s) (h' : ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) Y s) :
    ConvexMeasureCalculusNs2 a (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) Y s := (ConvexMeasureCalculusNs2.matrixDetDef h).sum_eq_lem_52 h'

theorem convex_measure_prop_of_matrix_lem_6 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, TensorLiouvilleNs168 σ c (t i)) (hc : -c ≤ φ) :
    ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ (-c)) :=
  convex_measure_prop_of_matrix_lem_32 (fun i => ((h i).convexMeasureDef_624 _).tendsto_eq_lem_446) ((convex_measure_eq_lem_836 (-c) φ).mono (by linarith))

theorem convex_measure_prop_of_matrix_lem_22 {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → ConvexMeasureCalculusNs2 a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    ConvexMeasureCalculusNs2 a (IsMatrixEqPred18 ρ X') (coreArithmeticDef_804 φ' (v * q) t') (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t) := by
  refine convex_measure_prop_of_matrix_lem_32 (fun i' => ?_) (((convex_measure_eq_lem_836 φ φ').mono hφ).trans (matrix_eq_lem_890 φ v))
  rw [show convexMeasureDef_624 ((v * q) · i') (t' i') = fun J => ∑ i, (q i i' : ℚ) • convexMeasureDef_624 (v · i) (t' i') J by
    funext J; ext j b
    simp only [convexMeasureDef_624, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine ConvexMeasureCalculusNs2.core_arithmetic_prop_lem_8 _ fun i => ?_
  by_cases hq : q i i' = 0
  · simpa [hq] using ConvexMeasureCalculusNs2.mvpoly_poly_eq_lem_20
  · exact (((ConvexMeasureCalculusNs2.matrix_linear_prop_of_matrix_det_lem_2 (tensor_liouville_eq_lem_840 σ _) fun _ => rfl).trans' ((h i i' hq).convexMeasureDef_624 _)).trans
      (convex_measure_prop_of_matrix_lem_2 φ v i)).mono (by simp)

theorem convex_measure_eq_of_matrix_lem_18 [DecidableEq ρ] {X : κ ⊕ ρ → IsMultiplicativeSpectrumPoint A σ} {t : ∀ i, (X i).AbelianHeightsNs14 Unit} {φ φ' : ℝ}
    (hφ : φ ≤ φ') (v : Matrix ρ κ ℤ)
    (h : ∀ j, ConvexMeasureCalculusNs2 0 (X (.inr j)) (t (.inr j)) (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ))
    (h' : ∀ j, ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ' (fromCols v 1) t) (IsMatrixEqPred18 ρ fun i => X (.inl i))
      (coreArithmeticDef_804 φ v fun i => t (.inl i)) ∧
    ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ fun i => X (.inl i)) (coreArithmeticDef_804 φ v fun i => t (.inl i)) (IsMatrixEqPred18 ρ X)
      (coreArithmeticDef_804 φ' (fromCols v 1) t) :=
  ⟨convex_measure_prop_of_matrix_lem_32 (Sum.rec (convex_measure_prop_of_matrix_lem_2 φ v) fun j =>
      (((h j).convexMeasureDef_624 _).trans (convex_measure_prop_lem_1366 _ φ)).trans (matrix_eq_lem_890 φ v))
      (((convex_measure_eq_lem_836 φ φ').mono (by linarith)).trans (matrix_eq_lem_890 φ v)),
    convex_measure_prop_of_matrix_lem_32 (fun k => convex_measure_prop_of_matrix_lem_2 φ' (fromCols v 1) (.inl k))
      (convex_measure_prop_lem_1286 fun j => ((h' j).convexMeasureDef_624 _).trans (convex_measure_prop_of_matrix_lem_2 φ' (fromCols v 1) (.inr j)))⟩

theorem convex_measure_prop_of_matrix_det_lem_6 (d : ConvexMeasureNs62 A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    TensorLiouvilleNs120 σ (convex_measure_eq_lem_7024 d (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ (p * v) t)) (convex_measure_eq_lem_7024 d (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ v t)) := by
  set P := (Int.castRingHom ℚ).mapMatrix p
  have hP : P * (Int.castRingHom ℚ).mapMatrix p' = 1 := by rw [← map_mul, hp, _root_.map_one]
  have hB : ConvexMeasureCalculusNs2 0 (IsMatrixEqPred18 ρ X) (coreArithmeticDef_804 φ (p * v) t) (IsMatrixEqPred18 ρ X) fun J => P * coreArithmeticDef_804 φ v t J := by
    refine convex_measure_prop_of_matrix_lem_32 (fun i => ?_) (ConvexMeasureCalculusNs2.trans ⟨_, tensor_liouville_eq_of_matrix_lem_26 (σ := σ)
      ((Int.castRingHom ℚ).mapMatrix p'), .of_forall fun J x _ => ⟨submodule_iff_lem_4 _, ?_⟩⟩
      ((matrix_eq_lem_890 φ v).mul fun _ => P))
    · rw [show convexMeasureDef_624 ((p * v) · i) (t i) = fun J => P * convexMeasureDef_624 (v · i) (t i) J by
        funext J; ext j b; simp [P, convexMeasureDef_624, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      exact (convex_measure_prop_of_matrix_lem_2 φ v i).mul _
    · rw [core_arithmetic_eq_lem_24950, convex_measure_eq_lem_6260, convex_measure_eq_lem_6260, _root_.map_smul, ← core_arithmetic_eq_lem_24950, hP, core_arithmetic_eq_lem_248]
  refine (hB.convex_measure_eq_lem_5796 d (matrix_eq_lem_2688 φ _)).trans fun ε hε => ?_
  filter_upwards [matrix_eq_lem_2688 (t := t) φ v, convex_measure_le_lem_2518 σ] with J matrix_eq_zero_lem_168 pos
  have hd : P.det = 1 := by rw [← RingHom.map_det, det, _root_.map_one]
  simp only [convex_measure_eq_lem_7024, d.det_log_eq_of_matrix_lem_4 ((IsMatrixEqPred18 ρ X).word J) matrix_eq_zero_lem_168 (hd ▸ one_ne_zero), hd]
  simp; positivity

theorem convex_measure_eq_of_matrix_lem_66 (d : ConvexMeasureNs62 A) {X : κ ⊕ κ' → IsMultiplicativeSpectrumPoint A σ} (t : ∀ i, (X i).AbelianHeightsNs14 Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    convex_measure_eq_lem_7024 d (IsMatrixEqPred18 (ρ ⊕ ρ') X) (coreArithmeticDef_804 φ (fromBlocks v w 0 v') t) J =
      convex_measure_eq_lem_7024 d ((IsMatrixEqPred18 ρ fun i => X (.inl i)).sum_eq_lem_52 (IsMatrixEqPred18 ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (coreArithmeticDef_804 φ v (fun i => t (.inl i)) J) (fromCols (lin_indep_exists_lem w (fun i => t (.inr i)) J) 0) 0
          (coreArithmeticDef_804 φ v' (fun i => t (.inr i)) J)) J := by
  let f : ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ') →
      (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ')
    | .inl (.inl ⟨k, b⟩) => .inl ⟨.inl k, b⟩ | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl ⟨k, b⟩) => .inl ⟨.inr k, b⟩ | .inr (.inr j) => .inr (.inr j)
  let g : (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ') →
      ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ')
    | .inl ⟨.inl k, b⟩ => .inl (.inl ⟨k, b⟩) | .inl ⟨.inr k, b⟩ => .inr (.inl ⟨k, b⟩)
    | .inr (.inl j) => .inl (.inr j) | .inr (.inr j) => .inr (.inr j)
  let e : _ ≃ _ := ⟨f, g, by rintro ((⟨_, _⟩ | _) | (⟨_, _⟩ | _)) <;> rfl,
    by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl⟩
  refine convex_measure_eq_of_matrix_lem_10 d e (convex_measure_eq_lem_7706 ((IsMatrixEqPred18 ρ _).word J) ((IsMatrixEqPred18 ρ' _).word J)) (fun x => ?_) ?_
  · rw [convex_measure_iff_lem_242, matrix_linear_iff_lem_678, convex_measure_iff_lem_242, convex_measure_iff_lem_242]
    exact ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, fun h => Sum.rec h.1 h.2⟩
  · rintro (k | k) ((⟨c, b⟩ | j) | (⟨c, b⟩ | j)) <;>
      simp [e, f, coreArithmeticDef_804, lin_indep_exists_lem, det_ne_zero_of_lin_indep_lem, convexMeasureDef_624, convex_measure_eq_lem_6826] <;> split_ifs <;> simp_all

end ConvexMeasureNs328
end PlacedTensorLiouville
