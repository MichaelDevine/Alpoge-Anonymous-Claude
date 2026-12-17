import Proofs.NumberField.NumberFieldMvpolyMatrixLe8
import Proofs.NumberField.NumberFieldMvpolyFinrankLe15
import Proofs.MvPolynomial.MvpolyFinsetCardLe2
import Proofs.NumberField.NumberFieldPlaceMatrixNeZero4
import Proofs.General.AuxLemmas239
import Proofs.MvPolynomial.MvpolyMatrixFinset

set_option autoImplicit false

namespace AuxNs4386
open NumberField Module aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (aux_sym_8097)

theorem aux_le_lem_7261 {G : ℕ → ℕ} (h : aux_sym_8606 G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem aux_lem_31518 {G : ℕ → ℕ} (h : aux_sym_8606 G) : aux_sym_8606 G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (aux_le_lem_7261 h b)⟩

theorem aux_lem_27346 {E G : ℕ → ℕ} (h : AuxNs395.AuxNs5905 E) (le : ∀ g, E g ≤ G g) : AuxNs3439.numberFieldPlaceMvpolyDef_17 G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 aux_sym_10106 =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 aux_sym_10106).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((aux_lem_28781 F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem aux_lem_11373 {E G : ℕ → ℕ} (h : AuxNs395.AuxNs5905 E) (hG : aux_sym_8606 G) (le : ∀ g, E g ≤ G g) :
    AuxNs3439.AuxNs2475 ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  AuxNs3439.aux_lem_26505 aux_lem_28781 _ _ ⟨aux_lem_31518 (aux_lem_31518 hG), fun _ => le_rfl⟩
    (AuxNs3439.aux_lem_31592 aux_lem_28781 AuxNs417.aux_lem_15452 _ _ ⟨aux_lem_31518 hG, fun _ => le_rfl⟩
      (aux_lem_27346 h fun g => (le g).trans (aux_le_lem_7261 hG g)) (aux_sym_8946.aux_lem_15168 _ _ ⟨hG, fun _ => le_rfl⟩)
      (aux_sym_8946.aux_lem_2020 _ _ ⟨hG, fun _ => le_rfl⟩))

def aux_sym_363 (g : ℕ) : ℕ := aux_sym_8097 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((aux_sym_363^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem aux_lem_28060 (k : ℕ) {a b : ℕ} (h : a ≤ b) : aux_sym_8097 k a ≤ aux_sym_8097 k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem aux_lem_3093 : aux_sym_8606 aux_sym_363 :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (aux_lem_28060 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem aux_lem_20125 : AuxNs3439.AuxNs2475 size :=
  aux_lem_11373 (AuxNs395.aux_lem_31764 aux_lem_21760 _ AuxNs395.aux_lem_10243) aux_lem_3093 fun _ => Nat.le_add_right _ _

theorem aux_le_lem_2231 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * auxDef_26 B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * numberFieldFinrankLogDef_102 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [auxDef_26, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem aux_lem_23572 {G : ℕ → ℕ} (h : AuxNs3439.AuxNs2475 G) : AuxNs2565.AuxNs2475 G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 => (h n σ ν B β ρ h1 h2 F x v ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (aux_le_lem_2231 _ F))

theorem aux_sym_2743 : AuxNs2565.AuxNs2475 size fun n d => size n * d ^ (size n + 1) := aux_lem_23572 aux_lem_20125

end AuxNs4386
