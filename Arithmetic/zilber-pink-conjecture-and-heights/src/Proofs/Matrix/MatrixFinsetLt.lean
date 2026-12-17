import Proofs.Matrix.MatrixSubgroupFinsetEq3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_18554 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191 := h_step_38883
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_40576 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_55870 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_5670 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191 := h_step_38883
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
variable {n : ℕ} {D : AuxStruct54}
theorem aux_lt_lem_763 (w : AuxNs2779) : detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 9)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => 0 < c ∧ ∀ Z y, AuxNs5263 D Z y → ∃ P, aux_sym_7659 D y P ((X + Z + 2) ^ c) := fun n =>
  let (.intro (b := _) c w) := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [aux_eq_lem_478, ← aux_eq_lem_9594]
      exact (a i).trans (aux_sym_5684 Y c.le_succ)⟩⟩⟩
theorem aux_lem_18895 (w : AuxNs2779) : AuxNs3929 := fun n => by
  classical
  obtain ⟨c, w⟩ := aux_lt_lem_763 w n
  refine ⟨1 + c * (e2 n + (aux_sym_2758 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_3389 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := aux_lem_18042 l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := aux_lem_173 v
  refine ⟨(R ×ˢ S).image fun p => (aux_sym_3395 p.1 * p.2.1 * aux_sym_3395 p.1⁻¹, aux_sym_47 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, aux_sym_7858, aux_sym_755⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := aux_lem_11007 g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ aux_sym_7858, ?_⟩
  · show aux_sym_7426 ℚ δ * p.1 * aux_sym_7426 ℚ δ⁻¹ * aux_sym_7426 ℚ (δ * γ) = aux_sym_7426 ℚ (δ * γ) * α
    rw [mul_assoc, ← aux_eq_lem_4990, inv_mul_cancel_left, aux_eq_lem_4990, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show aux_sym_1372 _ *ᵥ aux_sym_7426 ℝ δ *ᵥ p.2 = aux_sym_7426 ℝ δ *ᵥ p.2
    rw [aux_eq_lem_1740, aux_eq_lem_1740, aux_eq_lem_4940, aux_eq_lem_4940, mulVec_mulVec, mul_assoc, (aux_eq_lem_10532 δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← aux_sym_1750, ← aux_eq_lem_3448 r.1, mulVec_sub] at aux_sym_755
    rw [← aux_sym_1750, aux_sym_122.aux_sym_10662]
    exact aux_sym_755
theorem aux_lem_14266 : auxDef_5052 := fun _ => aux_lem_18895
end aux_sym_6671.aux_sym_10278.U
