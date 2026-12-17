import Proofs.Matrix.MatrixDetComplexEq12

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g} {s : AuxNs3304 g M} {c d : ℂ}

private theorem det_option_eq_of_matrix_lem (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem AuxNs3304.AuxNs5854.aux_sym_42 (h : s.AuxNs5854 c d P Q) (r : auxDef_1138 g M) (e : Bool) :
    complexDerivDef_40 M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.aux_sym_6674 Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem AuxNs3304.AuxNs5854.aux_sym_10858 (h : s.AuxNs5854 c d P Q) (f : auxDef_6132 g → auxDef_1138 g M) :
    detComplexDef_7 M f P ^ 4 = c ^ (4 * (Finset.univ.filter fun i => ¬ (f i).isRight).card + 8 * (g + 2)) *
      d ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) * (of fun i => s.aux_sym_6674 Q (f i)).det ^ 4 := by
  obtain ⟨B, ⟨X, A, Y, Z, hB, hA, aux_sym_5944⟩, h⟩ := h
  have e : (of fun i => complexDerivDef_40 M P (f i)) =
      of fun i j => (if (f i).isRight then d else c) * ((of fun i => s.aux_sym_6674 Q (f i)) * B) i j := by
    ext i j
    rw [of_apply, h (f i)]
    rfl
  have aux_sym_6395 : B.det ^ 4 = c ^ (8 * (g + 2)) := by
    rw [hB, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_pow, hA, aux_sym_5944]
    ring
  rw [detComplexDef_7, e, det_mul_column, det_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow,
    mul_pow, mul_pow, aux_sym_6395]
  ring

theorem AuxNs3304.AuxNs5854.aux_sym_124 (h : s.AuxNs5854 c d P Q) (f : Option (Fin g) → aux_sym_6119 (Fin g) M) :
    detComplexOptionDef M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) => s.aux_sym_6674 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) => complexDerivDef_40 M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.aux_sym_6674 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.aux_sym_6674 Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [AuxNs3304.aux_sym_6674, complexDerivDef_40]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, Fintype.sum_option, zero]
  rw [detComplexOptionDef, e, det_smul, det_mul, det_option_eq_of_matrix_lem, mul_pow, mul_pow, hA, Fintype.card_option, Fintype.card_fin]
  ring

theorem aux_eq_zero_lem_459 {f : auxDef_6132 g → auxDef_1138 g M} (h : ∀ i, ¬ (f i).isRight) (P : matrixComplexDef_67 g) :
    detComplexDef_7 M f P = 0 := by
  refine det_eq_zero_of_column_eq_zero (.inl (.inl true)) fun i => ?_
  simp [complexDerivDef_40, h i]

end AuxNs4304
