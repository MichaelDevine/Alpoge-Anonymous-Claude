import Proofs.Padic.PadicPolyMatrix
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Complex.ComplexFinsetCardIff
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix Polynomial aux_sym_6671.L
section
variable {n : ℕ} {Lt : MatrixSumStruct n} {F : Type} [Field F] [CharZero F] {h : aux_sym_3583 n F}
theorem aux_iff_lem_1621 (n : ℕ) : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 n) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  ⟨8 ^ 4 ^ n, aux_sym_4729.AuxNs4390.aux_sym_5058 n⟩
theorem det_iff_lem_3 (n : ℕ) : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 n) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ (Lt : MatrixSumStruct n) (F : Type) [Field F] [CharZero F] h, (aux_sym_9261 Lt ℚ).det ≠ 0 → AuxNs3573 Lt h → ∃ h', AuxNs3573 Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := aux_iff_lem_1621 n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, h_step_36518, e⟩ := z.aux_decl_210
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (aux_lem_13553 h_step_36518).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have aux_sym_7858 : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => aux_eq_lem_14903 h_step_36518 fun a' => by
    have := (aux_iff_lem_276 h_step_36518 e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((aux_iff_lem_276 h_step_36518 (aux_eq_lem_11761 e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.aux_sym_211, e, e, aux_sym_8511, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, aux_sym_8511, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := aux_sym_5566.aux_sym_5531.aux_decl_300 (L := Lt) (det_ne_zero_lem_53 u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 h_step_36518 x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, aux_sym_7858, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', aux_eq_lem_14903 h_step_36518 fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, poly_aeval_eq_lem_7, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (aux_lem_13553 h_step_36518).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (aux_iff_lem_276 h_step_36518 e1 i x).1 a d m ▸ b d
  · have t1 := aux_iff_lem_276 h_step_36518 (aux_eq_lem_11761 e) 0 x
    have t2 := aux_iff_lem_276 h_step_36518 e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : MatrixSumStruct n} {h : aux_sym_3583 n ℚ_[l]}
variable {e : Fin n → ℤ} {v : aux_sym_3583 n ℚ_[l]} {κ κ' : aux_sym_5046 n ℚ_[l]}
end
end aux_sym_6671.aux_sym_4504
