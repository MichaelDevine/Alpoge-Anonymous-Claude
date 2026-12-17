module

public import Proofs.WittVector.WittNumberFieldMvpoly14
public import Proofs.WittVector.WittMvpolyPoly30

@[expose] public section

namespace aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280

private theorem aux_le_lem_10205 (N c n : ℕ) : aux_decl_717 N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [aux_decl_717, pow_zero]; omega
  | succ n ih =>
    rw [aux_decl_717, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem aux_le_lem_8483 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ aux_sym_6031 a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = aux_sym_6031 a (N + c) := rfl

private theorem aux_le_lem_1975 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (b : ℕ) :
    aux_sym_6031 a b ≤ G' b := by
  obtain ⟨⟨hmono, h_step_19720⟩, aux_sym_6565⟩ := h
  have aux_sym_8526 : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (h_step_19720 x)
  have h_step_21241 : b ≤ G^[8] b := Function.id_le_iterate_of_id_le aux_sym_8526 8 b
  calc aux_sym_6031 a b ≤ G b := h_step_19720 b
    _ ≤ G (G^[8] b) := hmono h_step_21241
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := aux_sym_6565 b

theorem aux_lem_10700 : auxDef_4267 := by
  intro a G G' h N c n hn
  exact ⟨aux_decl_717 N c n, (aux_le_lem_10205 N c n).trans ((aux_le_lem_8483 hn).trans
    (aux_le_lem_1975 h _)), aux_sym_5167.aux_sym_10678.Loc.AuxNs302.aux_lem_23726 aux_sym_10562 N c n⟩

end aux_sym_5167.V.AuxNs391

end
