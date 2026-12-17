import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Matrix.MatrixDetComplexDefs2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.E
open Matrix aux_sym_4729 aux_sym_4729.K aux_sym_4729.AuxNs924 aux_sym_4729.K.P Submodule

variable {s : Sc} {i j k R : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {q : ℚ}
theorem aux_sym_6188 {A : Matrix σ τ ℚ} (h : ∀ x y, aux_sym_1701 (s.aux_sym_326 j) (A x y)) : aux_sym_8737 ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
theorem aux_decl_274 (s : Sc) (n : ℕ) {j : ℕ} [h : aux_sym_3623 ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by first | decide | omega) : aux_sym_1701 (s.aux_sym_326 n) q :=
  (aux_sym_13 s n (h := h) l : auxDef_6426 ℚ _ q) ()
instance aux_lem_18589 [DecidableEq σ] [aux_sym_2733 s (Fintype.card σ) k] {A : Matrix σ σ ℚ} [h : aux_sym_8737 ℚ s A i] : aux_sym_8737 ℚ s A⁻¹ (max k i + 7) := aux_sym_6188 fun x y => by
  have : aux_sym_8737 ℚ s (A.updateRow y (Pi.single x 1)) (i + 1) := aux_sym_6188 fun a b => by
    rw [updateRow_apply]
    split_ifs <;> exact aux_decl_274 s _
  have : aux_sym_8737 ℚ s A.det (max k i + 3) := ⟨aux_sym_13 s _⟩
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  exact aux_decl_274 s _
theorem aux_lem_24355 (h : q.num.natAbs ≤ R) (h' : q.den ≤ R) : aux_sym_1701 R q := by
  refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, fun e => ?_, ?_, fun i => ?_, by simp⟩
  · simpa [-map_natCast, -eq_intCast] using congrArg (Polynomial.coeff · 1) e
  · rw [Polynomial.natDegree_sub_C]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (q.pos.trans_le h'))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> rw [abs_le] <;> omega
variable (aux_sym_1298 : ringHomComplexNormDef)
include aux_sym_1298
theorem aux_lem_15454 (h : aux_sym_1701 R q) : q.den ≤ R ∧ |q.num| ≤ R := (aux_sym_1298 R q (aux_sym_2284 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem aux_le_lem_2999 {z : ℤ} (h : aux_sym_1701 R (z : ℚ)) : |z| ≤ R := (aux_lem_15454 aux_sym_1298 h).2
theorem den (h : aux_sym_1701 R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos (aux_lem_15454 aux_sym_1298 h).1
  exact ⟨c * q.num, by rw [e]; push_cast; linear_combination -(c : ℚ) * q.den_mul_eq_num⟩
omit aux_sym_1298
theorem aux_eq_lem_6854 (a b R : ℕ) : A a (A b R) = A (a + b) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_sym_7314 (w : auxDef_7849) (aux_sym_638 : complexDef_149) (B : aux_sym_6058 R) {β : Type} [AuxNs165 ℝ β] [aux_sym_2733 (aux_sym_10768 B) (aux_decl_368 ℝ β) i] {S : β → Prop} (h : aux_sym_7622 auxDef_4665 (aux_sym_10768 B) (fun _ => S) i) {x : β} (m : S x)
    (c : {x | S x}.Countable) : aux_sym_8737 ℝ (aux_sym_10768 B) x (i + 5) := by
  have := (w Unit β _ ((aux_sym_10768 B).aux_sym_8675 (i + 2)) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (fun _ p => S p.2) (h.comp (Unit × β) Prod.snd _).up.h () () x m).2 c
  rw [show A 2 ((aux_sym_10768 B).aux_sym_326 (i + 2)) = (aux_sym_10768 B).aux_sym_326 (i + 4) from (aux_eq_lem_6854 2 (i + 2) R).trans (congrArg (A · R) (by omega))] at this
  exact ⟨((aux_sym_10768 B).aux_decl_289 (i + 4)).symm ▸ aux_sym_638.2.1 Unit β _ ((aux_sym_10768 B).aux_sym_8675 (i + 4)) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) () x (·.elim) this.1⟩
end AuxNs5875.E
