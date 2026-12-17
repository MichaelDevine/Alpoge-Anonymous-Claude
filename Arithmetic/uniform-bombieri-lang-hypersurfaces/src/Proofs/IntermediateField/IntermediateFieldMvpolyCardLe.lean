import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyCardEq
set_option autoImplicit false
open IntermediateField AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace AuxNs6474

namespace IntermediateFieldMvpolyNs7
theorem aux_lem_28344 (m n x : ℕ) : (ack m)^[n] x ≤ ack (m + 1) (n + x) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', show n + 1 + x = n + x + 1 by omega, ack_succ_succ]
    exact ack_mono_right _ ih
theorem aux_sym_105 (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]; omega
theorem aux_sym_8248 (k x : ℕ) : AuxNs3482.aux_sym_8248 k x ≤ (ack 3)^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', AuxNs3482.aux_eq_lem_13993]; exact (aux_sym_105 _).trans (ack_mono_right _ ih)
theorem aux_sym_378 (x : ℕ) : 70000 * x + 70000 ≤ (ack 3)^[20] x := by
  have h : ∀ k, 2 ^ k * (x + 1) ≤ (ack 3)^[k] x + 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ack_mono_left ((ack 3)^[k] x) (show 2 ≤ 3 by omega)
      simp only [ack_two] at a
      rw [Function.iterate_succ_apply', pow_succ, mul_right_comm]; omega
  have := h 20
  omega
theorem aux_decl_21 (j x : ℕ) : A j x ≤ ack (j + 4) (70000 * x + 70000) := by
  induction j generalizing x with
  | zero => rw [aux_lem_1191, AuxNs3482.T]; exact (aux_sym_8248 _ _).trans ((aux_lem_28344 3 _ _).trans (ack_mono_right _ (by omega)))
  | succ j ih =>
    have s : ∀ y, A j y ≤ (ack (j + 4))^[21] y := fun y => by
      rw [Function.iterate_succ_apply']
      exact (ih y).trans (ack_mono_right _ ((aux_sym_378 y).trans
        (Monotone.iterate_le_of_le (ack_mono_right 3) (fun z => ack_mono_left z (by omega)) 20 y)))
    have t := Monotone.iterate_le_of_le (aux_lem_29977 j) s (x + 99) x
    rw [← Function.iterate_mul] at t
    rw [aux_eq_lem_9293]
    exact t.trans ((aux_lem_28344 _ _ _).trans (ack_mono_right _ (by omega)))
theorem aux_sym_9019 (y : ℕ) : 70000 * (y + 1) + 70000 ≤ ack 5 y ∨ y = 0 := by
  rcases y with _ | y
  · exact .inr rfl
  refine .inl ((aux_sym_378 _).trans ((aux_lem_28344 3 _ _).trans ?_))
  rw [ack_succ_succ 4 y]
  refine ack_mono_right _ ?_
  have h : ∀ z, 22 + z ≤ ack 5 z := fun z => by
    induction z with
    | zero =>
      have a : ack 5 0 = ack 3 (ack 3 1) := by rw [ack_succ_zero, ack_succ_succ, ack_succ_zero]
      rw [a, ack_three 1, ack_three]; norm_num
    | succ z ih => have := ack_strictMono_right 5 (show z < z + 1 by omega); omega
  have : 22 + y ≤ ack (4 + 1) y := h y
  omega
end IntermediateFieldMvpolyNs7
theorem aux_lem_22207 : auxDef_5006 := by
  refine ⟨fun _ _ _ _ => aux_sym_4136, fun j x => aux_le_lem_1850 j, fun j _ _ _ => aux_lem_28344 j, fun j x h => (IntermediateFieldMvpolyNs7.aux_decl_21 j x).trans ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [ack_succ_succ (j + 4) y]
  exact ack_mono_right _ (((IntermediateFieldMvpolyNs7.aux_sym_9019 y).resolve_right (by omega)).trans (ack_mono_left y (by omega)))
end AuxNs6474
