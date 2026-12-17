import Proofs.Matrix.MatrixZmodPrime8

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3865

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem coeff_eq_of_matrix_lem_2 (t : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) (α : Bool) (l : A) :
    (matrixDef_12 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixDef_12, matrixDef_287, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem aux_lem_15481 (t : AuxNs265 p) {w : Matrix Bool A (AuxNs265 p)} (hw : AuxNs564 w) :
    AuxNs564 (matrixDef_12 t w) := by
  unfold AuxNs564 at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coeff_eq_of_matrix_lem_2] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem of_zmod_lem_262 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : AuxNs265 p) - (b : AuxNs265 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p) (a : ZMod p) = algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective e'

end AuxNs3865

open AuxNs3865

theorem aux_lem_22797 : AuxNs3865 := by
  intro h_step_14264 h_step_28269 h_step_41740 h_step_53000 h_step_15448 p _ _ W n ζ ξ κ _ _ _ _ h_step_41516 aux_sym_7773 A _ _ Z w j k N c s aux_sym_5944 hw hinj hunit
    hc0 hc1 hcle
  show dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) (fun v => c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j))
      (auxDef_5373 s)) ((∑ v, c v) • ξ Z (matrixDef_12 s w) (nnrealDef_161 j)) ≤ √(2 * κ)
  have hframe : ∀ t : AuxNs265 p, AuxNs564 (matrixDef_12 t w) := fun t => aux_lem_15481 t hw
  have h_step_14260 : ∀ v, aux_sym_2804 (ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j)) =
      aux_sym_2804 (ξ Z (matrixDef_12 s w) (nnrealDef_161 j)) := by
    intro v
    have h1 := (h_step_28269 p W n ζ ξ κ h_step_41516 Z (matrixDef_12 (N v : AuxNs265 p) w) j aux_sym_5944 (hframe _)).1
    have h2 := (h_step_28269 p W n ζ ξ κ h_step_41516 Z (matrixDef_12 s w) j aux_sym_5944 (hframe s)).1
    exact (pow_left_inj₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, aux_sym_8244⟩ := h_step_28269 p W n ζ ξ κ h_step_41516 Z (matrixDef_12 s w) j aux_sym_5944 (hframe s)
  have aux_sym_8036 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have h_step_16059 := h_step_14264 p W n ζ ξ κ h_step_41516 Z w j (N 0) (N 1) s aux_sym_5944 hw (of_zmod_lem_262 aux_sym_8036)
  have h_step_2673 := h_step_15448 p W k N (fun v => c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j)) s hinj
  simp only [hc0, hc1, one_smul, h_step_16059, aux_sym_10020.aux_eq_lem_14871, h_step_14260] at h_step_2673
  rw [← Finset.sum_mul] at h_step_2673
  have h_step_25907 := h_step_53000 p W n ζ ξ κ h_step_41516 aux_sym_7773 Z w j (k + 2) N c s aux_sym_5944 hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have h_step_33349 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [h_step_33349] at h_step_25907
  rw [hsum]
  exact h_step_41740 p W _ _ _ _ κ h_step_25907 (by exact_mod_cast h_step_2673) g2 aux_sym_8244

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
