import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.Matrix.MatrixDetFinset22

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5566
open aux_sym_6671 aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
variable {F F' : ℕ → ℕ} {R k n : ℕ} {P : ∀ {n l : ℕ}, AuxNs4060 n l → ℕ → AuxStruct24 l → Prop} {X : Prop} {e : X = aux_sym_6671.aux_sym_5566.AuxNs366 P}

variable (F P) in
def AuxNs861 : Prop := ∀ n l (H : AuxNs4060 n l), Std H → ∀ R, aux_sym_6058 R → Sc R H.L → ∃ c ≤ F R, 0 < c ∧ ∀ Λ, P H c Λ
variable (F X) in
def aux_sym_10849 (_ : X = aux_sym_6671.aux_sym_5566.AuxNs366 P) : Prop := AuxNs861 F P
theorem AuxNs861.mono (h : AuxNs861 F P) (a : ∀ R, aux_sym_6058 R → F R ≤ F' R) : AuxNs861 F' P := fun n l H σ R b s =>
  (h n l H σ R b s).imp fun _ c => ⟨c.1.trans (a R b), c.2⟩
theorem aux_le_lem_8616 (h : aux_sym_6058 R) : 99 ≤ R := le_trans (by norm_num) h
theorem aux_le_lem_7395 (h : aux_sym_6058 R) (a : k < R) : aux_sym_6157 R k ≤ A 1 R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.one_le_two_pow (n := x); rw [ack_three, pow_add]; omega
  have q : ∀ {x y}, x ≤ y → 2 ^ x ≤ ack 3 y := fun b => (p _).trans (ack_mono_right 3 b)
  have r := Nat.lt_two_pow_self (n := R)
  have s : R * R ≤ 2 ^ R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((by omega : 4 ≤ 99).trans (aux_le_lem_8616 h))
    clear * -
    induction m with
    | zero => norm_num
    | succ m ih => rw [add_right_comm, pow_succ]; nlinarith
  calc aux_sym_6157 R k ≤ (2 ^ R) ^ R ^ k := Nat.pow_le_pow_left r.le _
    _ = 2 ^ R ^ (k + 1) := by rw [← pow_mul, pow_succ']
    _ ≤ ack 3 (ack 3 (ack 4 R)) := q (((Nat.pow_le_pow_left r.le _).trans (pow_mul 2 R _).ge).trans
      (q (((Nat.mul_le_mul_left R a).trans s).trans ((p R).trans (ack_mono_left R (by omega : 3 ≤ 4))))))
    _ = ack 4 (R + 1 + 1) := by rw [ack_succ_succ, ack_succ_succ]
    _ ≤ ack 6 R := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem aux_le_lem_3396 (g : AuxStruct114 F) (h : aux_sym_6058 R) (a : k ≤ 98 := by omega) : aux_sym_6157 R k ≤ F R := (aux_le_lem_7395 h (by have := aux_le_lem_8616 h; omega)).trans
  ((Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) (by omega : 1 ≤ 9) R).trans (g.le R))
theorem aux_sym_10849.to (h : aux_sym_10849 (aux_sym_6157 · k) X e) (g : AuxStruct114 F) (a : k ≤ 98 := by omega) : aux_sym_10849 F X e := AuxNs861.mono h fun _ b => aux_le_lem_3396 g b a
theorem aux_lem_19178 {L : MatrixSumStruct n} (h : aux_sym_6058 R) (s : Sc R L) : 99 ≤ R ∧ n ≤ R ∧ R ≤ aux_sym_6157 R 3 ∧ (n + 1) ^ n ≤ aux_sym_6157 R 3 ∧ n ^ n ≤ aux_sym_6157 R 3 ∧ n ^ n * n ≤ aux_sym_6157 R 3 ∧
    99 * aux_sym_6157 R 3 ≤ aux_sym_6157 R 4 ∧ 99 * aux_sym_6157 R 4 ≤ aux_sym_6157 R 5 ∧ 99 * aux_sym_6157 R 5 ≤ aux_sym_6157 R 6 ∧ 99 * aux_sym_6157 R 6 ≤ aux_sym_6157 R 7 := by
  have a := aux_le_lem_8616 h
  have b := s.1
  have c : (n + 1) ^ (n + 1) ≤ aux_sym_6157 R 3 := (Nat.pow_le_pow_left (show n + 1 ≤ R ^ 2 by nlinarith) _).trans
    ((pow_mul R 2 _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul a a])))
  have d := (Nat.pow_le_pow_right n.succ_pos n.le_succ).trans c
  exact ⟨a, b, aux_le_lem_8309 a, d, (Nat.pow_le_pow_left n.le_succ _).trans d, (Nat.pow_le_pow_left n.le_succ (n + 1)).trans c,
    aux_lem_8076 a, aux_lem_8076 a, aux_lem_8076 a, aux_lem_8076 a⟩

end aux_sym_4729.aux_sym_5566
