module

public import Proofs.Measure.MeasureMatrixDetEq11
import Proofs.Matrix.MatrixLogEnnreal15
import Proofs.Matrix.MatrixSubmoduleEnnrealEq7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable (A : aux_sym_279)

open Classical in
def aux_sym_2148 {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive AuxNs2679 : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : AuxNs2679 ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      AuxNs2679 ι' (aux_sym_4418 (aux_sym_2148 e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      AuxNs2679 ι S a c (A.auxDef_10820 (aux_sym_2148 e v) S + X)
        (y + a (e none) * (aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_2148 e v) S)) - Real.log (1 + c (e none)))

def sumDef_134 {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * aux_sym_3844.aux_sym_6360 (U j) + Real.binEntropy (aux_sym_3844.aux_sym_6360 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

private theorem of_option_lem_40 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    AuxNs1625.AuxStruct11 (aux_sym_2148 e v) (AuxNs1625.matrixDef_360 e) (AuxNs1625.auxDef_3920 e v) (AuxNs1625.matrixDef_275 e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [Matrix.mul_apply, aux_sym_2148, AuxNs1625.matrixDef_360, Matrix.one_apply, ← e.sum_comp,
      Fintype.sum_option]
  · simp [Matrix.mul_apply, aux_sym_2148, AuxNs1625.aux_sym_3018, AuxNs1625.auxDef_3920, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [Matrix.mul_apply, aux_sym_2148, AuxNs1625.matrixDef_360, AuxNs1625.aux_sym_3018, AuxNs1625.auxDef_3920, AuxNs1625.matrixDef_275,
        Matrix.one_apply]

private theorem AuxNs2679.unfold (h : A.AuxNs2679 ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      AuxNs1625.AuxNs1628 S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ => S, 0, AuxNs1625.AuxNs1628.aux_sym_209 S a c⟩
  | step e v S a c X y aux_sym_6589 _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, AuxNs1625.AuxNs1628.aux_decl_83 e (of_option_lem_40 e v) aux_sym_6589 hT⟩

theorem AuxNs2679.aux_le_lem_613 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.aux_decl_72)
    (h : A.AuxNs2679 ι (aux_sym_10033.aux_sym_3244 U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.sumDef_134 U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.aux_le_lem_613 hU

omit [Fintype ι] in
private theorem eq_of_matrix_lem_774 {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * aux_sym_2775 R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, aux_sym_2775]

private theorem aux_eq_lem_8528 (e : ι ≃ κ) (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_decl_290 e S) = aux_sym_3844.aux_sym_6360 S := by
  refine le_antisymm (aux_sym_3844.le_of_matrix_lem_64 _ _) ?_
  simpa only [aux_sym_10005.aux_eq_lem_13609 rfl] using aux_sym_3844.le_of_matrix_lem_64 (aux_sym_2775 ℚ e.symm) (aux_decl_290 e S)

theorem AuxNs2679.aux_decl_290 (h : A.AuxNs2679 ι S a c X y) (e : ι ≃ κ) :
    A.AuxNs2679 κ (aux_decl_290 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact AuxNs2679.nil κ _ _ _
  | step p v S a c X y aux_sym_6589 hX =>
    have h₁ : aux_sym_4418 (aux_sym_2148 (p.trans e) v) (aux_decl_290 e S) = aux_sym_4418 (aux_sym_2148 p v) S := by
      simp only [aux_sym_4418, aux_decl_290, AuxStruct26.Sub.aux_eq_lem_195]
      congr 1
      rw [eq_of_matrix_lem_774]
      ext j k
      simp [aux_sym_9362, aux_sym_2148]
    have h₂ : A.auxDef_10820 (aux_sym_2148 (p.trans e) v) (aux_decl_290 e S) = A.auxDef_10820 (aux_sym_2148 p v) S := by
      simp only [auxDef_10820]
      congr 1
      funext ℓ
      rw [← A.eq_of_matrix_lem_39 ℓ e (Equiv.refl _) (aux_sym_2148 p v) S]
      rfl
    have := AuxNs2679.step (p.trans e) v (aux_decl_290 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using aux_sym_6589) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, aux_eq_lem_8528] at this
    simpa using this

theorem AuxNs2679.shift (h : A.AuxNs2679 ι S a c X y) (α : ℝ) :
    A.AuxNs2679 ι S (fun j => a j + α) c X (y + α * aux_sym_3844.aux_sym_6360 S) := by
  induction h with
  | nil ι S a c =>
    rw [aux_sym_10005.aux_eq_lem_13290 S ⊥, aux_sym_3844.aux_eq_zero_lem_1398, mul_zero, add_zero]
    exact AuxNs2679.nil ι _ _ _
  | step e v S a c X y aux_sym_6589 _ ih =>
    convert AuxNs2679.step e v S (fun j => a j + α) c X _ (fun j hj => by linarith [aux_sym_6589 j hj]) ih
      using 1
    ring

private theorem log_le_lem_782 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem AuxNs2679.aux_decl_297 (h : A.AuxNs2679 ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.AuxNs2679 ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, AuxNs2679.nil ι _ _ _⟩
  | step e v S a c X y aux_sym_6589 _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, AuxNs2679.step e v S a (fun j => c j + c' j) X y' aux_sym_6589 ?_⟩
    · have := log_le_lem_782 (c (e none)) (c' (e none))
      rw [AuxNs1625.sum_lem_131 e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end aux_sym_279
end aux_sym_4249
