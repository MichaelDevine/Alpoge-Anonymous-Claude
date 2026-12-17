module

public import Proofs.Measure.MeasureMatrixTendsto6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs1252
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} {σ : AuxNs4239} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section h_step_7922
variable {X X' : aux_sym_5458 A σ} {t : X.AuxNs196 Unit} {t' : X'.AuxNs196 Unit}

def aux_decl_828 (v : ρ → ℤ) (t : X.AuxNs196 Unit) : X.AuxNs196 ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem aux_eq_lem_546 (v : ρ → ℤ) (t : X.AuxNs196 Unit) : aux_decl_828 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [aux_decl_828, Matrix.mul_apply]

omit [Fintype ρ] in
theorem aux_sym_2512.aux_decl_828 (h : aux_sym_2512 a X' t' X t) (v : ρ → ℤ) : aux_sym_2512 a X' (aux_decl_828 v t') X (aux_decl_828 v t) := by
  simpa only [aux_eq_lem_546] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem AuxNs5455.aux_decl_828 (h : AuxNs5455 σ a t) (v : ρ → ℤ) : AuxNs5455 σ a (aux_decl_828 v t) := by
  simpa only [aux_eq_lem_546, zero_add] using (of_matrix_lem_163 (of fun j (_ : Unit) => (v j : ℚ))).mul (aux_lem_12576 σ _) h

theorem aux_lem_25752 (v : ρ → ℤ) (φ : ℝ) :
    aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (aux_decl_828 (X := aux_sym_5458.top A σ Unit) v (matrixDef_326 σ Unit φ)) (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) := by
  refine ⟨_, of_matrix_lem_163 (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨aux_lem_554 _, ?_⟩⟩
  rw [aux_eq_lem_546, aux_sym_10662, aux_eq_lem_13572, aux_eq_lem_13572, _root_.map_smul]

theorem of_matrix_lem_283 [DecidableEq ρ] {φ : ℝ} {s : X.AuxNs196 ρ} (h : ∀ j, aux_sym_2512 a (aux_sym_5458.top A σ Unit)
    (aux_decl_828 (X := aux_sym_5458.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixDef_326 σ Unit φ)) X s) :
    aux_sym_2512 a (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) X s := by
  let col (j : ρ) := aux_decl_828 (X := aux_sym_5458.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixDef_326 σ Unit φ)
  have one : ∀ j, aux_sym_2512 0 (aux_sym_5458.top A σ ρ) (fun J => col j J * aux_sym_10991 ℚ fun _ : Unit => j) (aux_sym_5458.top A σ Unit) (col j) :=
    fun j => .aux_lem_1078 (fun _ _ => j) fun J x _ => ⟨aux_lem_554 _, by rw [aux_sym_10662, aux_eq_lem_8387]⟩
  have sum := aux_sym_2512.aux_sym_39 Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, aux_decl_828, matrixDef_326, aux_sym_10991, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end h_step_7922

variable {X : κ → aux_sym_5458 A σ} {X' : κ' → aux_sym_5458 A σ} {t : ∀ i, (X i).AuxNs196 Unit} {t' : ∀ i, (X' i).AuxNs196 Unit}

def aux_sym_425 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AuxNs196 Unit) : (aux_sym_5458.aux_decl_341 X).AuxNs196 ρ := aux_sym_3327 fun i => aux_decl_828 (v · i) (t i)
abbrev auxDef_2084 (ρ : Type) [Fintype ρ] (X : κ → aux_sym_5458 A σ) : aux_sym_5458 A σ := (aux_sym_5458.aux_decl_341 X).aux_decl_306 (aux_sym_5458.top A σ ρ)
def aux_sym_3054 (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AuxNs196 Unit) : (auxDef_2084 ρ X).AuxNs196 ρ :=
  fun J => fromCols (aux_sym_425 v t J) (matrixDef_326 σ ρ φ J)

theorem aux_iff_lem_1364 {J : ℕ} {x} :
    x ∈ ((auxDef_2084 ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (aux_lem_554 _)).trans aux_sym_5458.aux_iff_lem_22

theorem of_matrix_lem_38 (φ : ℝ) (v : Matrix ρ κ ℤ) : aux_sym_2512 0 (aux_sym_5458.aux_decl_341 X) (aux_sym_425 v t) (auxDef_2084 ρ X) (aux_sym_3054 φ v t) :=
  .aux_lem_60 _ (aux_sym_5458.top A σ ρ) _ _
theorem of_matrix_lem_110 (φ : ℝ) (v : Matrix ρ κ ℤ) : aux_sym_2512 0 (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) (auxDef_2084 ρ X) (aux_sym_3054 φ v t) :=
  .aux_lem_608 _ (aux_sym_5458.top A σ ρ) _ _
theorem of_matrix_lem_35 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    aux_sym_2512 0 (X i) (aux_decl_828 (v · i) (t i)) (auxDef_2084 ρ X) (aux_sym_3054 φ v t) :=
  (aux_sym_2512.aux_sym_362 X (fun i => aux_decl_828 (v · i) (t i)) i).trans (of_matrix_lem_38 φ v)
theorem of_matrix_lem_339 (φ : ℝ) (v : Matrix ρ κ ℤ) : aux_sym_142 (auxDef_2084 ρ X) (aux_sym_3054 φ v t) := (of_matrix_lem_110 φ v).aux_sym_21 (aux_lem_25325 φ)

theorem aux_lem_28334 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : aux_sym_5458 A σ} {s : Y.AuxNs196 ρ}
    (h : ∀ i, aux_sym_2512 a (X i) (aux_decl_828 (v · i) (t i)) Y s) (h' : aux_sym_2512 a (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) Y s) :
    aux_sym_2512 a (auxDef_2084 ρ X) (aux_sym_3054 φ v t) Y s :=
  (aux_sym_2512.aux_decl_341 h).aux_decl_306 h'

theorem of_matrix_lem_85 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, AuxNs5455 σ c (t i)) (hc : -c ≤ φ) :
    aux_sym_2512 0 (auxDef_2084 ρ X) (aux_sym_3054 φ v t) (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ (-c)) :=
  aux_lem_28334 (fun i => ((h i).aux_decl_828 _).aux_lem_23372) ((aux_lem_3534 _ _).mono (by linarith))

theorem of_matrix_lem_225 {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → aux_sym_2512 a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    aux_sym_2512 a (auxDef_2084 ρ X') (aux_sym_3054 φ' (v * q) t') (auxDef_2084 ρ X) (aux_sym_3054 φ v t) := by
  refine aux_lem_28334 (fun i' => ?_) (((aux_lem_3534 φ φ').mono hφ).trans (of_matrix_lem_110 φ v))
  have term : ∀ i, aux_sym_2512 a (X' i') (fun J => (q i i' : ℚ) • aux_decl_828 (v · i) (t' i') J) (auxDef_2084 ρ X) (aux_sym_3054 φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using aux_sym_2512.aux_sym_256
    · have := (aux_sym_2512.aux_lem_287 (aux_lem_28410 σ (q i i')) fun _ => rfl).trans' ((h i i' hq).aux_decl_828 (v · i))
      rw [zero_add] at this
      exact this.trans (of_matrix_lem_35 φ v i)
  convert aux_sym_2512.aux_sym_39 Finset.univ term using 2 with J
  ext j k
  simp [aux_decl_828, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem of_matrix_lem_28 [DecidableEq ρ] {X : κ ⊕ ρ → aux_sym_5458 A σ} {t : ∀ i, (X i).AuxNs196 Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, aux_sym_2512 0 (X (.inr j)) (t (.inr j)) (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ))
    (h' : ∀ j, aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    aux_sym_2512 0 (auxDef_2084 ρ X) (aux_sym_3054 φ' (fromCols v 1) t) (auxDef_2084 ρ fun i => X (.inl i)) (aux_sym_3054 φ v fun i => t (.inl i)) ∧
    aux_sym_2512 0 (auxDef_2084 ρ fun i => X (.inl i)) (aux_sym_3054 φ v fun i => t (.inl i)) (auxDef_2084 ρ X) (aux_sym_3054 φ' (fromCols v 1) t) := by
  refine ⟨aux_lem_28334 ?_ (((aux_lem_3534 φ φ').mono (by linarith)).trans (of_matrix_lem_110 φ v)),
    aux_lem_28334 (fun i => of_matrix_lem_35 φ' (fromCols v 1) (.inl i))
      (of_matrix_lem_283 fun j => ((h' j).aux_decl_828 _).trans (of_matrix_lem_35 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact of_matrix_lem_35 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).aux_decl_828 _).trans (aux_lem_25752 _ φ)).trans (of_matrix_lem_110 φ v)

theorem of_matrix_det_lem_22 (d : AuxNs273 A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    AuxNs3748 σ (aux_sym_10069 d (auxDef_2084 ρ X) (aux_sym_3054 φ (p * v) t)) (aux_sym_10069 d (auxDef_2084 ρ X) (aux_sym_3054 φ v t)) := by
  have le : aux_sym_2512 0 (auxDef_2084 ρ X) (aux_sym_3054 φ (p * v) t) (auxDef_2084 ρ X) fun J => aux_sym_9362 ℚ p * aux_sym_3054 φ v t J := by
    refine aux_lem_28334 (fun i => .trans (.aux_lem_439 fun J => ?_) ((of_matrix_lem_35 φ v i).mul fun _ => aux_sym_9362 ℚ p))
      (.trans ⟨_, of_matrix_lem_163 (aux_sym_9362 ℚ p'), .of_forall fun J x _ => ⟨aux_lem_554 _, ?_⟩⟩
        ((of_matrix_lem_110 φ v).mul fun _ => aux_sym_9362 ℚ p))
    · ext j k
      simp [aux_decl_828, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : aux_sym_9362 ℚ p * aux_sym_9362 ℚ p' = 1 := by
        rw [aux_sym_9362, aux_sym_9362, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [aux_sym_10662, aux_eq_lem_13572, aux_eq_lem_13572, _root_.map_smul, aux_sym_2966, this, aux_sym_324]
  have aux_sym_5933 : (aux_sym_9362 ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.aux_lem_25552 d (of_matrix_lem_339 φ _)).trans fun ε hε => ?_
  filter_upwards [of_matrix_lem_339 (t := t) φ v, eventually_filter_le_lem_8 σ 0 hε] with J full aux_sym_5952
  rw [aux_sym_10069, d.det_log_eq_of_matrix_lem_3 ((auxDef_2084 ρ X).word J) full (aux_sym_5933 ▸ one_ne_zero), aux_sym_5933]
  simpa [aux_sym_10069] using aux_sym_5952

theorem of_matrix_lem_146 (d : AuxNs273 A) {X : κ ⊕ κ' → aux_sym_5458 A σ} (t : ∀ i, (X i).AuxNs196 Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    aux_sym_10069 d (auxDef_2084 (ρ ⊕ ρ') X) (aux_sym_3054 φ (fromBlocks v w 0 v') t) J =
      aux_sym_10069 d ((auxDef_2084 ρ fun i => X (.inl i)).aux_decl_306 (auxDef_2084 ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (aux_sym_3054 φ v (fun i => t (.inl i)) J) (fromCols (aux_sym_425 w (fun i => t (.inr i)) J) 0) 0
          (aux_sym_3054 φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine eq_of_matrix_lem_34 d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (aux_sym_5458.word _ J) (fun x => ?_) ?_
  · refine aux_iff_lem_1364.trans (Sum.forall.trans (aux_iff_lem_1132.trans ?_).symm)
    exact and_congr (aux_iff_lem_1364 (X := fun i => X (.inl i))) (aux_iff_lem_1364 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [aux_sym_3054, aux_sym_425, aux_sym_3327, aux_decl_828, aux_eq_lem_14769]

end AuxNs1252
end aux_sym_4249
