import Proofs.Matrix.MatrixDetSubmoduleIff7
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixComplexLe2
import Proofs.Matrix.MatrixSubmoduleComplex15
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_7990
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458)
section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
end
variable {D₀ D : AuxStruct54} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem aux_eq_lem_2581 (s₀ : auxDef_194 D₀) {s : aux_sym_5046 D₀.n ℚ} (h : ∀ ω ∈ auxDef_2239 D₀, ω * s = s * ω) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 s)) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ D ι N X, aux_sym_8415 D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ auxDef_2239 D, ω * t = t * ω) ∧ matrixDef_334 ((N + 2) ^ c) t := .up (.aux_sym_1392 (ext s₀ h) fun R b z => aux_sym_4729.W.AuxStruct4.aux_lem_20896 b s₀ (aux_sym_4729.aux_sym_10314.aux_iff_lem_965.1 z.1).2.1 h (aux_sym_4729.aux_sym_10314.AuxNs6209.den b z.2))
theorem aux_lem_1117 : AuxNs3180 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := of_det_lem_2 a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have aux_sym_9577 : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (aux_lem_153 a).e), (aux_lem_153 a).h⟩, a.2.2.2⟩, aux_lem_29732 a, aux_lem_9774 i ?_,
    fun t => aux_lem_18024 (aux_lem_19203 a i t) ((Nat.le_mul_of_pos_right _ aux_sym_9577).trans l), fun t => aux_lem_29261 (aux_lem_21359 a h i t) l,
    fun e j => ⟨fun t => by simpa using aux_lem_19203 a j t, fun t => by simpa [e] using aux_lem_21359 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end aux_sym_6671.aux_sym_6529.aux_sym_7990
