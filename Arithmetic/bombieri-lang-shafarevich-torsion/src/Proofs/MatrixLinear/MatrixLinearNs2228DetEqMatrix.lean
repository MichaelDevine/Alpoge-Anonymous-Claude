import Proofs.MatrixLinear.MatrixLinearNs1116MatrixLinearEq

noncomputable section

open Matrix

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2228

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.MatrixLinearNs1116

theorem det_eq_of_matrix_lem_134 {c P : ℕ} (G : Fin (c + 1) → Space2 P) (β : Fin (c + 1) → Fin P) (l : Fin P)
    (w : Space2 P) :
    (matrixDef_92 G (Fin.cons l β) w).det = w l * (Matrix.of fun a b => G a (β b)).det +
      ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (matrixDef_92 (fun a' => G (a.succAbove a')) β w).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (matrixDef_92 G (Fin.cons l β) w).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => G a (β b) := by
    ext x y
    simp [matrixDef_92, Fin.succAbove_zero]
  have hs : ∀ a : Fin (c + 1), (matrixDef_92 G (Fin.cons l β) w).submatrix a.succ.succAbove Fin.succ =
      matrixDef_92 (fun a' => G (a.succAbove a')) β w := by
    intro a
    ext x y
    refine Fin.cases ?_ (fun x => ?_) x
    · simp [matrixDef_92]
    · simp [matrixDef_92, Fin.succ_succAbove_succ]
  simp only [h0, hs]
  simp [matrixDef_92, Fin.val_succ]

theorem det_eq_of_submodule_matrix_lem {c P : ℕ} (G : Fin (c + 1) → Space2 P) (β : Fin (c + 1) → Fin P)
    (s : Fin (c + 1) → Space2 P) (w : Space2 P) (hG : ∀ a, G a ∈ Submodule.span ℂ (Set.range s))
    (hw : w ∈ Submodule.span ℂ (Set.range s)) :
    (Matrix.of fun a b => G a (β b)).det • w =
      ∑ a : Fin (c + 1), ((-1) ^ (a : ℕ) * (matrixDef_92 (fun a' => G (a.succAbove a')) β w).det) • G a := by
  ext l
  have hz : (matrixDef_92 G (Fin.cons l β) w).det = 0 := by
    have hB : matrixDef_92 G (Fin.cons l β) w =
        Matrix.of fun a b => (vecCons w G a) ((Fin.cons l β : Fin (c + 2) → Fin P) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [matrixDef_92]
    rw [hB]
    refine matrix_det_eq_zero_of_submodule_lem _ s (fun a => ?_) _
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hw
    · simpa using hG a
  rw [det_eq_of_matrix_lem_134] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have : ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (matrixDef_92 (fun a' => G (a.succAbove a')) β w).det =
      -∑ a : Fin (c + 1), (-1) ^ (a : ℕ) * (matrixDef_92 (fun a' => G (a.succAbove a')) β w).det * G a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this] at hz
  linear_combination hz

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2228
