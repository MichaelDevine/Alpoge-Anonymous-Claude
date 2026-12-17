import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe10
import Proofs.Finrank.FinrankFinsetLe
set_option autoImplicit false

namespace AuxNs3535.Z
open MvPolynomial hiding funext
open aux_sym_10583 AuxNs AuxNs5267 AuxNs5267.Y AuxNs3482 AuxNs3482.C AuxNs6005 AuxNs6005.Z Matrix
open Module (finrank)
attribute [local irreducible] aux_sym_8248

theorem aux_le_lem_1027 {i c : ℕ} {f : ℕ → ℕ} (b : aux_sym_5701 i c f) (h : c ≤ 65536) (x : ℕ) : f x ≤ ack (i + 1) (ack 6 x) :=
  ((b x).trans (aux_lem_11896 _ _ _)).trans (ack_mono_right _ (((Nat.add_le_add_left h x).trans (aux_le_lem_8309 0 _)).trans (aux_le_lem_7597 0 x)))
theorem aux_le_lem_3983 (k : ℕ) : k ≤ aux_sym_5807 k := aux_le_lem_3138 (Nat.zero_le _) le_rfl
theorem aux_le_lem_2576 {k : ℕ} (h : 2 ≤ k) : (T 50 k * aux_sym_5807 k + 2) * W (aux_sym_5807 k) ≤ ack 7 k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have l : n + 2 ≤ aux_sym_5807 (n + 2) := aux_le_lem_3138 (Nat.zero_le _) le_rfl
  have b : aux_sym_5701 5 _ fun x => T 3 (W (aux_sym_5807 x)) := (aux_lem_1771 (by omega) 3).comp (aux_sym_5701.comp (c := 17) (f := W) (fun x => (aux_lem_2305 x).trans
    (Monotone.le_iterate_of_le (ack_mono_right 5) (fun y => ack_mono_left y (by omega)) 17 x)) (aux_lem_2305.aux_sym_333 (by omega) 110))
  rw [ack_succ_succ, ack_succ_succ]
  exact ((aux_decl_769 3 0 (.mul (.add (.mul (.aux_decl_256 (aux_sym_8093 0 (AuxNs915 50 l))) (.aux_decl_256 (aux_sym_8093 0 (aux_le_lem_6157 _)))) .aux_sym_373) (.aux_decl_256 (aux_le_lem_4708 0 _)))).trans
    (aux_le_lem_1027 b (by omega) _)).trans (ack_mono_right _ (ack_mono_right _ (by have := add_lt_ack (6 + 1) n; omega)))
theorem aux_lem_805 {s δ n : ℕ} (h : 3 ≤ s) (d : δ ≤ s) (l : n ≤ W (s + ack 7 s)) : ack 7 s * δ ^ n ≤ ack 8 s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have a := (lt_ack_right 7 (m + 3)).le
  have w := (aux_le_lem_4708 1 _).trans (aux_le_lem_6157 (T 1 (ack 7 (m + 3))))
  replace l := l.trans (aux_lem_19003 (aux_decl_769 1 0 (.add (.aux_decl_256 (aux_sym_8093 0 a)) (.aux_decl_256 (aux_le_lem_4708 0 _))) le_rfl))
  refine ((aux_decl_769 3 0 (.mul (.aux_decl_256 (aux_sym_8093 0 w)) (.pow (.aux_decl_256 (aux_sym_8093 0 (d.trans (a.trans w)))) (.aux_decl_256 (aux_sym_8093 0 l))))).trans
    (aux_le_lem_1027 ((aux_lem_1771 (by omega) 3).comp (aux_lem_2305.comp (aux_lem_1771 (by omega) 1))) (by omega) _)).trans ?_
  rw [ack_succ_succ 7, ack_succ_succ 7, ack_succ_succ 7]
  exact ack_le_ack (by omega) (ack_le_ack (by omega) (ack_mono_right _ (by have := add_lt_ack (7 + 1) m; omega)))

end AuxNs3535.Z
