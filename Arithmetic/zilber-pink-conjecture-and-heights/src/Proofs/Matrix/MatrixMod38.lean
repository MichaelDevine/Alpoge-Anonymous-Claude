import Proofs.Matrix.MatrixLinearMapExpEq
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
variable {D : AuxStruct54} {T C : ℕ} {x y h : aux_sym_3583 D.n ℝ} {t : aux_sym_5046 D.n ℚ}
theorem aux_lem_26169 : AuxNs3200 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => aux_eq_lem_15580 c s a.1⟩
theorem aux_lem_21095 (u : AuxNs3390) : AuxNs2640 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, aux_sym_1323, aux_sym_9054⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (aux_lem_29334 a).1
  have e := aux_eq_lem_15580 le_rfl S r ⟨q, q0, by omega, aux_sym_9054⟩ m.2
  obtain ⟨P, b, ψ, -, K, aux_sym_5223⟩ := log_eq_lem_75 S
  refine ⟨x, ⟨K.1, ?_⟩, K.aux_sym_8070 (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := aux_eq_lem_1221 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [aux_sym_5223, aux_decl_16] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have aux_sym_9222 : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have aux_sym_5336 := (aux_lem_14130 S k y).trans (aux_lem_2302 Y (aux_lem_2302 Y (i := 1) (by rw [pow_one]; linarith) aux_sym_9222 T.cast_nonneg)
    ((aux_le_lem_5906 (aux_sym_10142 m.1)).trans (aux_le_lem_5953 l Y)) ((aux_sym_1771 m.1).aux_sym_4426 _))
  have aux_sym_5555 := aux_lem_18243 Y aux_sym_5336 (((aux_le_lem_5906 (aux_sym_10142 K.1)).trans (aux_le_lem_5953 l Y)).trans (aux_sym_5684 Y (by omega)))
  rw [aux_decl_452, aux_eq_lem_9594]
  linarith [aux_lem_18243 Y aux_sym_5555 aux_sym_5555, (aux_sym_1771 K.1).aux_lem_975 y x]
theorem aux_lem_12735 : auxDef_4583 := fun _ u _ => aux_lem_21095 u
end aux_sym_6671.aux_sym_10278.U
