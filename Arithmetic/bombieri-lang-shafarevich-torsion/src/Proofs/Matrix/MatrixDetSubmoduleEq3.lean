import Proofs.MvPolynomial.MvpolyMatrixDetEq7

noncomputable section

open Matrix

namespace aux_sym_5167.AuxNs5459.AuxNs376.MatrixDetNs41

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.MvpolyMatrixNs16

theorem matrix_det_eq_lem_59 {c P : ℕ} (G : Fin (c + 1) → AuxStruct22 P) (β : Fin (c + 1) → Fin P) (l : Fin P)
    (w : AuxStruct22 P) :
    (aux_sym_1050 G (Fin.cons l β) w).det = w l * (Matrix.of fun a b => G a (β b)).det +
      ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (aux_sym_1050 (fun a' => G (a.succAbove a')) β w).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (aux_sym_1050 G (Fin.cons l β) w).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => G a (β b) := by
    ext x y
    simp [aux_sym_1050, Fin.succAbove_zero]
  have hs : ∀ a : Fin (c + 1), (aux_sym_1050 G (Fin.cons l β) w).submatrix a.succ.succAbove Fin.succ =
      aux_sym_1050 (fun a' => G (a.succAbove a')) β w := by
    intro a
    ext x y
    refine Fin.cases ?_ (fun x => ?_) x
    · simp [aux_sym_1050]
    · simp [aux_sym_1050, Fin.succ_succAbove_succ]
  simp only [h0, hs]
  simp [aux_sym_1050, Fin.val_succ]

theorem sum_lem_174 {c P : ℕ} (G : Fin (c + 1) → AuxStruct22 P) (β : Fin (c + 1) → Fin P)
    (s : Fin (c + 1) → AuxStruct22 P) (w : AuxStruct22 P) (hG : ∀ a, G a ∈ Submodule.span ℂ (Set.range s))
    (hw : w ∈ Submodule.span ℂ (Set.range s)) :
    (Matrix.of fun a b => G a (β b)).det • w =
      ∑ a : Fin (c + 1), ((-1) ^ (a : ℕ) * (aux_sym_1050 (fun a' => G (a.succAbove a')) β w).det) • G a := by
  ext l
  have hz : (aux_sym_1050 G (Fin.cons l β) w).det = 0 := by
    have hB : aux_sym_1050 G (Fin.cons l β) w =
        Matrix.of fun a b => (vecCons w G a) ((Fin.cons l β : Fin (c + 2) → Fin P) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [aux_sym_1050]
    rw [hB]
    refine matrix_det_eq_zero_of_submodule_lem_2 _ s (fun a => ?_) _
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hw
    · simpa using hG a
  rw [matrix_det_eq_lem_59] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have : ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (aux_sym_1050 (fun a' => G (a.succAbove a')) β w).det =
      -∑ a : Fin (c + 1), (-1) ^ (a : ℕ) * (aux_sym_1050 (fun a' => G (a.succAbove a')) β w).det * G a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this] at hz
  linear_combination hz

end aux_sym_5167.AuxNs5459.AuxNs376.MatrixDetNs41
