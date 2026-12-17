import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.Polynomial.PolyMatrixDetEq51
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Matrix.MatrixTraceComplexDefs

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace aux_sym_4729.aux_sym_10314.AuxNs6209
open aux_sym_6671 Matrix aux_sym_6671.aux_sym_10278
open aux_sym_6671.W (matrixDef_334)

theorem den {R m n : ℕ} (b : aux_sym_4729.aux_sym_6058 R) {s : Matrix (Fin m) (Fin n) ℚ} (h : (aux_sym_10453 s).p R) : matrixDef_334 (A 2 R) s :=
  (W.AuxStruct4.den K.AuxNs366.aux_sym_1298 (iff_of_matrix_lem_23.1 h)).imp fun _ u => ⟨u.1, u.2.1.trans ((K.aux_le_lem_3231 b _).trans (K.P.aux_le_lem_2368 1 _)), u.2.2⟩
theorem aux_le_lem_5219 {R : ℕ} (b : aux_sym_4729.aux_sym_6058 R) {D : AuxStruct54} (s : aux_sym_270 D.L R) {y v : aux_sym_3583 D.n ℝ} (h : auxDef_6426 ℝ R y) (h' : auxDef_6426 ℝ R v) : aux_sym_8639 D y v ≤ A 2 R := by
  have : K.aux_sym_9112 (K.aux_sym_4813 b) D.L 0 := ⟨s⟩
  have : K.aux_sym_8737 ℝ (K.aux_sym_4813 b) y 0 := ⟨h⟩
  have : K.aux_sym_8737 ℝ (K.aux_sym_4813 b) v 0 := ⟨h'⟩
  have a : aux_sym_1701 (A 1 R) (aux_sym_8639 D y v) := AuxNs924.aux_sym_8505 (K.aux_sym_13 (K := ℝ) (K.aux_sym_4813 b) 99 (b := aux_sym_8639 D y v) (by decide) ()) (K.aux_le_lem_1210 b 99)
  have := (K.AuxNs366.aux_sym_1298 _ _ (K.AuxNs6209.aux_sym_2284 Complex.ofRealHom a)).1
  rw [Complex.ofRealHom_eq_coe, Complex.norm_real] at this
  exact ((Real.le_norm_self _).trans this).trans (by exact_mod_cast lt_ack_right 6 (A 1 R))
variable [Sc]
theorem aux_le_lem_1500 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : aux_sym_2678 ((aux_sym_10453 D).aux_decl_400 (aux_sym_10208 y)) 4 aux_sym_10453 fun K : ℕ => ∀ i, aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 (Pi.single i 1))) ≤ K :=
  .aux_sym_1392 (j := 2) (let ⟨K, h⟩ := (Set.finite_range fun i => aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 (Pi.single i 1)))).bddAbove
    (exists_nat_ge K).imp fun _ k i => (h ⟨i, rfl⟩).trans k) fun R b s => ⟨_, le_refl (A 2 R), fun i => aux_le_lem_5219 b (aux_iff_lem_965.1 s.1).2.1 (aux_lem_27691.1 s.2)
      fun j => (Rat.cast_intCast (α := ℝ) _).symm.subst (motive := aux_sym_1701 R) (AuxNs924.aux_lem_17504 (c := Pi.single (M := fun _ => ℤ) i 1 j.1) (by
        have := K.P.aux_sym_105 b (k := 1)
        rw [Pi.single_apply]; split_ifs <;> simp [this]) (K.P.aux_sym_105 b))⟩

end aux_sym_4729.aux_sym_10314.AuxNs6209
