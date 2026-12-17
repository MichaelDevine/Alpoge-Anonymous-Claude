import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.NumberField.NumberFieldMatrixDet64
import Proofs.Matrix.MatrixDetComplexEq21
import Proofs.NumberField.NumberFieldMvpolyMatrixLe4
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Finset.ExpLogFinset14

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open Matrix

theorem aux_le_lem_7708 {R : ℕ} (h : 1 ≤ R) : ack 5 (R + 10) ≤ A 1 R := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  show ack 5 (m + 1 + 10) ≤ ack 6 (m + 1)
  rw [show ack 6 (m + 1) = ack 5 (ack 6 m) from ack_succ_succ 5 m]
  refine ack_mono_right 5 ?_
  have h1 : 2 ^ (m + 5) = 2 ^ m * 32 := by rw [pow_add]; norm_num
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 := Nat.lt_two_pow_self (n := 2 ^ (m + 5))
  have h4 := aux_sym_4729.N.aux_sym_7269 m
  omega
theorem aux_le_lem_1494 {k R : ℕ} (h : 1 ≤ R) (l : k ≤ 5) : aux_sym_3620.E k R ≤ A 1 R :=
  (aux_sym_3620.G.aux_le_lem_7292 (lt_ack_right 5 R).le k).trans ((ack_mono_right 5 (by omega)).trans (aux_le_lem_7708 h))
theorem aux_le_lem_4040 {n R : ℕ} (hR : aux_sym_6058 R) (hn : n ≤ R) : aux_sym_9078.N.aux_sym_27 n ≤ A 1 R := by
  have := aux_sym_3620.G.aux_lem_17724 (R := R) (g := n) hR hn
  have := aux_le_lem_1494 (k := 1) (R := R) (by unfold aux_sym_6058 at hR; omega) (by norm_num)
  omega
theorem of_matrix_lem_7 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : aux_sym_9078.aux_sym_7418 c Q χ) (h0 : 0 ≤ c') (l : c' ≤ c) :
    aux_sym_9078.aux_sym_7418 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))
theorem aux_lem_33325 : auxDef_8013 := fun n R hR hn Q hQ => by
  obtain ⟨-, H⟩ := aux_sym_4729.W.aux_lem_14144 aux_sym_9078.N.aux_lem_17742 aux_sym_9078.aux_lem_15994 n
  obtain ⟨P, χ, w⟩ := H Q hQ
  have aux_sym_6612 : (0 : ℝ) < aux_sym_9078.N.aux_sym_27 n := by exact_mod_cast aux_sym_9078.N.aux_lt_lem_743 n
  have r1 : (aux_sym_9078.N.aux_sym_27 n : ℝ) ≤ A 1 R := by exact_mod_cast aux_le_lem_4040 hR hn
  exact ⟨P, χ, of_matrix_lem_7 w (by positivity) (one_div_le_one_div_of_le aux_sym_6612 r1)⟩

end aux_sym_4729.aux_sym_3388
