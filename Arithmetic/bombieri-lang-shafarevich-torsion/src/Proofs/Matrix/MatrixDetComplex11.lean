module

public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

private theorem complex_deriv_lem_149 {g : ℕ} {c d : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c z) (hd : DifferentiableAt ℂ d z) (hz : d z ≠ 0)
    (v : Fin g → ℂ) :
    fderiv ℂ (fun w => c w / d w) z v =
      (fderiv ℂ c z v * d z - c z * fderiv ℂ d z v) / d z ^ 2 := by
  have h := hc.hasFDerivAt.mul ((hasDerivAt_inv hz).comp_hasFDerivAt z hd.hasFDerivAt)
  have h_step_55675 : (fun w => c w / d w) = c * (Inv.inv ∘ d) := by
    ext w
    simp [div_eq_mul_inv]
  rw [h_step_55675, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Function.comp_apply]
  field_simp
  ring

private theorem matrix_det_eq_of_complex_lem_2 {g : ℕ}
    (A : Matrix (Option (Fin g)) (Option (Fin g)) ℂ) (hA : ∀ j, A (some j) none = 0) :
    A.det = (Matrix.of fun j k : Fin g => A (some j) (some k)).det * A none none := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g)) A]
  have h_step_8435 :
      reindex (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g)) A =
      fromBlocks (Matrix.of fun j k : Fin g => A (some j) (some k)) 0
        (Matrix.of fun (_ : PUnit.{1}) k => A none (some k))
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => A none none) := by
    ext (i | i) (j | j) <;> simp [hA]
  rw [h_step_8435, det_fromBlocks_zero₁₂,
    det_unique (of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => A none none)]
  rfl

private theorem det_eq_of_matrix_complex_lem_15 {g : ℕ}
    (P : Matrix (Option (Fin g)) (Option (Fin g)) ℂ) (hP : ∀ j, P none (some j) = 0)
    (hnone : P none none = 1) (hsome : ∀ j k, P (some j) (some k) = if j = k then 1 else 0) :
    P.det = 1 := by
  rw [← Matrix.det_transpose, matrix_det_eq_of_complex_lem_2 _ (fun j => by simp [hP])]
  have aux_sym_8526 : (Matrix.of fun j k : Fin g => Pᵀ (some j) (some k)) = 1 := by
    ext j k
    simp [hsome, Matrix.one_apply, eq_comm]
  rw [aux_sym_8526]
  simp [hnone]

theorem aux_lem_26297 : matrixDetComplexDef_36 := by
  intro g f z hf h0
  set W := (Matrix.of fun s t : Option (Fin g) =>
    t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)) with hW
  let q : Fin g → ℂ := fun j => f (some j) z / f none z
  let P : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s s' =>
    s'.elim (s.elim 1 q) fun j' => if s = some j' then 1 else 0
  let V : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    s.elim (W none t) fun j => W (some j) t - q j * W none t
  have h_step_14783 : W = P * V := by
    ext s t
    rw [Matrix.mul_apply, Fintype.sum_option]
    cases s with
    | none => simp [P, V]
    | some i => simp [P, V]
  have h_step_18576 : P.det = 1 :=
    det_eq_of_matrix_complex_lem_15 P (fun j => by simp [P]) (by simp [P])
      (fun j k => by simp [P])
  have h_step_49127 : ∀ j, V (some j) none = 0 := by
    intro j
    simp [V, hW, q]
    field_simp
    simp
  have h_step_4373 : V none none = f none z := by simp [V, hW]
  have h_step_37171 : (Matrix.of fun j k : Fin g => V (some j) (some k)) = f none z •
      Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1) := by
    ext j k
    simp only [V, hW, q, of_apply, Option.elim, Matrix.smul_apply, smul_eq_mul,
      complex_deriv_lem_149 (hf _) (hf _) h0]
    field_simp
  rw [h_step_14783, det_mul, h_step_18576, matrix_det_eq_of_complex_lem_2 V h_step_49127, h_step_37171, h_step_4373, det_smul,
    Fintype.card_fin]
  ring

end aux_sym_5167.aux_sym_6953
