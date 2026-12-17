import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.Complex.DetComplexLe
import Proofs.General.AuxLeLemmas198
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.General.AuxLeLemmas209
import Proofs.MvPolynomial.MvpolySubmoduleLe2

set_option autoImplicit false
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 AuxNs4961
variable {R R' a b j x : ℕ} {F : ℕ → ℕ} {D : AuxStruct54}
theorem aux_decl_38 (h : a ≤ A j R) : a ≤ (x + 2) ^ A j R := h.trans (Nat.lt_pow_self (by omega)).le
theorem aux_sym_7971 {c : ℕ} (h : a ≤ (x + 2) ^ c) (l : c ≤ b) : a ≤ (x + 2) ^ b := h.trans (Nat.pow_le_pow_right (by omega) l)
section
variable (aux_sym_8675 : aux_sym_6058 R)
include aux_sym_8675
theorem aux_sym_253 (h : a ≤ aux_sym_3620.E j R) (l : j ≤ 999 := by decide) : a ≤ A 3 R :=
  h.trans ((aux_sym_3620.aux_le_lem_7764 (lt_ack_right 5 R).le j).trans ((ack_le_ack (Nat.le_succ 5)
    (up (AuxNs4961.ad aux_sym_8675 (j := 0) le_rfl (aux_sym_2745 aux_sym_8675 (by omega))) : _ ≤ A 2 R)).trans_eq aux_eq_lem_3028.symm))
theorem aux_le_lem_56 : x ≤ (x + 2) ^ A j R := (Nat.le_add_right x 2).trans (Nat.le_self_pow (Nat.ne_of_gt (aux_sym_2745 aux_sym_8675 (by decide))) _)
theorem aux_sym_4055 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a + b ≤ (x + 2) ^ A (j + 1) R :=
  aux_sym_7971 (c := A j R + 1) (by rw [pow_succ, mul_add]; omega) (AuxNs4961.ad aux_sym_8675 le_rfl (aux_sym_2745 aux_sym_8675 (by decide)))
theorem aux_sym_7848 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a * b ≤ (x + 2) ^ A (j + 1) R :=
  aux_sym_7971 ((Nat.mul_le_mul p q).trans_eq (pow_add ..).symm) (AuxNs4961.ad aux_sym_8675 le_rfl le_rfl)
theorem aux_decl_331 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ A j R) : a ^ b ≤ (x + 2) ^ A (j + 1) R :=
  aux_sym_7971 ((Nat.pow_le_pow_left p b).trans_eq (pow_mul ..).symm) (aux_sym_255 aux_sym_8675 le_rfl q)
end
theorem aux_sym_10656 (g : AuxStruct114 F) (R : ℕ) : R ≤ F R := (aux_sym_151 le_rfl).trans (g.le R)
theorem aux_sym_2349 (g : AuxStruct114 F) (i R : ℕ) : R ≤ F^[i] R := Function.id_le_iterate_of_id_le (aux_sym_10656 g) i R
theorem aux_le_lem_3118 (g : AuxStruct114 F) (i R : ℕ) : A (9 * i) R ≤ F^[i] R := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← aux_eq_lem_6854]; exact (g.le _).trans (g.mono h)
theorem aux_sym_249 (g : AuxStruct114 F) {i : ℕ} (h : a ≤ A j (F^[i] R)) (l : j ≤ 450 := by decide) (l' : i ≤ 49 := by decide) : a ≤ aux_sym_8270 F R :=
  (up h l).trans ((aux_le_lem_3118 g 50 _).trans ((Function.iterate_add_apply F 50 i R).ge.trans
    (Function.monotone_iterate_of_id_le (aux_sym_10656 g) (by omega) R)))
theorem aux_lem_25768 {K β : Type} [Field K] [AuxNs165 K β] {z : β} (h : auxDef_6426 K R z) (l : R ≤ R') : auxDef_6426 K R' z := fun i => AuxNs924.aux_sym_8505 (h i) l
theorem aux_lem_33514 {σ τ : Type} {α : Matrix σ τ ℚ} (h : AuxNs4330 R α) (l : R ≤ R') : AuxNs4330 R' α := fun i k => AuxNs924.aux_sym_8505 (h i k) l
theorem aux_lem_30134 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, aux_lem_25768 h.2.2 l⟩
theorem aux_lem_13301 (h : aux_sym_2788 D R) : AuxNs4961.aux_sym_1601 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem aux_lem_30014 (h : AuxNs4961.aux_sym_1601 D R) (l : R ≤ R') : AuxNs4961.aux_sym_1601 D R' := ⟨h.1.trans l, fun i k m => (h.2 i k m).trans l⟩
theorem aux_le_lem_670 (h : AuxNs4961.aux_sym_1601 D R) (i k) : |aux_sym_9261 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
theorem aux_lem_1861 {z : ℂ} (h : aux_sym_1701 R z) : IsIntegral ℚ z := let ⟨P, p0, _, _, aux_sym_874⟩ := h
  IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0,
    (Polynomial.aeval_map_algebraMap ℚ z P).trans aux_sym_874⟩
theorem intermediate_field_finrank_le_of_complex_lem {z : ℂ} (h : aux_sym_1701 R z) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ R := by
  rw [IntermediateField.adjoin.finrank (aux_lem_1861 h)]
  obtain ⟨P, p0, pd, -, aux_sym_874⟩ := h
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ)
    Int.cast_injective).2 p0) ((Polynomial.aeval_map_algebraMap ℚ z P).trans aux_sym_874))).trans (Polynomial.natDegree_map_le.trans pd)
theorem aux_lem_24355 {q : ℚ} (h : aux_sym_1701 R q) : q.den ≤ R ∧ |q.num| ≤ R := (K.AuxNs366.aux_sym_1298 R q (K.AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem aux_sym_713 {q : ℚ} (h : aux_sym_1701 R q) : ∃ m : ℤ, (m : ℚ) = R.factorial * q ∧ |m| ≤ (R.factorial * R : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos (aux_lem_24355 h).1
  refine ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos)) (aux_lem_24355 h).2 (abs_nonneg _) (Nat.cast_nonneg _)
end aux_sym_4729.AuxNs4685
