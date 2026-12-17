import Proofs.MvPolynomial.MvpolyMatrixDet203
import Proofs.Matrix.MatrixTraceComplexDefs

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : aux_sym_6058 Z) {P : MvPolynomial σ ℂ}
include z
theorem of_complex_lem_731 (l : Fintype.card σ ≤ Z) (p : AuxNs30 Z P) {x : σ → ℂ} (s : ∀ i, aux_sym_1701 Z (x i)) : aux_sym_1701 (A 1 Z) (eval x P) := by
  classical
  have : aux_sym_2733 (aux_sym_4813 z) (Fintype.card σ) 0 := ⟨l⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 z) x 0 := ⟨fun i => s i.1⟩
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 z) p
  exact aux_lem_7231 (K.aux_sym_13 (K := ℂ) (aux_sym_4813 z) 99 (b := eval x P) (by decide) ()) (aux_le_lem_1210 z 99)
theorem mvpoly_lem_186 (p : AuxNs30 Z P) (o : σ) : AuxNs30 (A 1 Z) (pderiv o P) :=
  AuxNs924.aux_sym_2248 (aux_sym_4970.aux_lem_17191 p (le_trans (by decide) z) o) (((aux_sym_4813 z).aux_sym_212 0 4).trans (aux_le_lem_1210 z 1))
theorem prod_of_complex_lem_8 (l : n ≤ Z) (l' : w ≤ Z) {b : Fin n → ℂ} (s : ∀ i, aux_sym_1701 Z (b i)) : aux_sym_1701 (A 1 Z) ((∏ i, (0 - b i)) ^ w) := by
  have : aux_sym_2733 (aux_sym_4813 z) n 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_4813 z) w 0 := ⟨l'⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_4813 z) (b i) 0 := fun i => ⟨fun _ => s i⟩
  exact aux_lem_7231 (K.aux_sym_13 (K := ℂ) (aux_sym_4813 z) 99 (b := (∏ i, (0 - b i)) ^ w) (by decide) ()) (aux_le_lem_1210 z 99)
theorem det_of_matrix_complex_lem_9 (l : n ≤ Z) (l' : w ≤ Z) {a : Matrix (Fin n) (Fin n) ℂ} (s : ∀ i k, aux_sym_1701 Z (a i k)) : aux_sym_1701 (A 1 Z) (a.det ^ w) := by
  have : aux_sym_2733 (aux_sym_4813 z) n 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_4813 z) w 0 := ⟨l'⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 z) a 0 := ⟨fun i => s i.1 i.2.1⟩
  exact aux_lem_7231 (K.aux_sym_13 (K := ℂ) (aux_sym_4813 z) 99 (b := a.det ^ w) (by decide) ()) (aux_le_lem_1210 z 99)
theorem aux_lem_32291 (p : 0 < w) (l : w ≤ Z) {t u : ℂ} (s : aux_sym_1701 Z u) (e : t ^ w = u) : aux_sym_1701 (A 2 Z) t := by
  have : aux_sym_2733 (aux_sym_4813 z) w 0 := ⟨l⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 z) u 0 := ⟨fun _ => s⟩
  have aux_sym_6979 : aux_sym_7951 ℂ ((aux_sym_4813 z).aux_sym_326 99) fun p : Unit × ℂ => p.2 ^ w - u := aux_sym_68 _ 99
  have n : ∃ t : ℂ, t ^ w - u ≠ 0 := (eq_or_ne u 0).elim (fun q => ⟨1, by simp [q]⟩) fun q => ⟨0, by simp [q, p.ne']⟩
  exact aux_lem_7231 (AuxNs366.aux_sym_8548.1 Unit ℂ _ ((aux_sym_4813 z).aux_sym_8675 99) (Nat.zero_le _) (aux_sym_5 _ _ 99) () t (·.elim) (aux_lem_9572 aux_sym_6979 (sub_eq_zero.2 e) n) ())
    ((aux_lem_23026 1 (aux_le_lem_1210 z 99)).trans_eq (aux_eq_lem_9196 1 1 Z))
omit [Fintype κ] in
theorem aux_lem_15515 (l : w ≤ Z) {x : κ → ℂ} (h : aux_sym_1633 Z x) : aux_sym_1633 (A 1 Z) fun i => x i ^ w :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => eq_zero_of_pow_eq_zero (congrFun e i)), s ^ w, pow_ne_zero _ a, fun i => by
    have := det_of_matrix_complex_lem_9 z (n := 1) (le_trans (by decide) z) l (a := of fun _ _ => s * x i) fun _ _ => b i
    rwa [det_fin_one, of_apply, mul_pow] at this⟩
end aux_sym_4729.aux_sym_6445.AuxNs3854
