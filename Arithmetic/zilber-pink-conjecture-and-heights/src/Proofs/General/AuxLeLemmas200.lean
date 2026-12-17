import Proofs.Complex.ComplexMod23

set_option autoImplicit false
namespace aux_sym_4729.J
variable {m i : ℕ} {F : Sc} {X : Sc → Prop}
theorem aux_le_lem_1029 (h : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((aux_decl_43 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem aux_lem_7445 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 3 (aux_sym_8270^[i] (B m)) := fun R => by
  have u := aux_le_lem_1029 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [aux_lem_14892, B, ← Function.iterate_mul]
  exact (aux_le_lem_4610 ..).trans (aux_decl_43 _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (aux_sym_273 (by omega) w v u (by omega))))
theorem aux_lem_32808 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 5 (aux_sym_4729.aux_sym_17 (aux_sym_8270^[i] (B m))) := fun R => by
  have t := aux_lem_7445 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (aux_le_lem_1029 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold aux_sym_4729.aux_sym_17
  generalize aux_sym_8270^[i] (B m) R = y at t
  rw [aux_lem_14892, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (aux_le_lem_4610 ..).trans (aux_decl_43 _ (aux_sym_273 (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem aux_sym_2504.aux_sym_9127 (M : AuxNs407 X) (k : ℕ) (h : AuxStruct114 (B m) → X (aux_sym_8270^[k] (aux_sym_4729.aux_sym_17 (aux_sym_8270^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 9000 := by decide) :
    aux_sym_2504 (m + 1) k X := fun _ _ l => M _ _ (aux_lem_25700 (aux_lem_20590 (aux_lem_27188 (aux_lem_28081 a) i)) ((aux_lem_32808 a b).B.trans l) k) (h (aux_lem_28081 a))
theorem aux_sym_9607 (a : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) (h : aux_sym_6058 R) : aux_sym_8270^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (aux_lem_7445 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact aux_decl_43 _ (aux_decl_43 _ (aux_decl_43 _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
theorem aux_sym_2504.aux_sym_10714 (M : AuxNs407 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = aux_sym_8270^[k] (aux_sym_4729.aux_sym_17 (aux_sym_8270^[j] G)))
    (h : ∀ F, AuxStruct114 F → B m ≤ F → X (T (aux_sym_8270^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 9000 := by decide) : aux_sym_2504 (m + 1) k X :=
  .aux_sym_9127 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem aux_sym_2504.aux_lem_24782 (h : ∀ F G, AuxStruct114 F → B m ≤ F → (∀ R, aux_sym_4729.aux_sym_17 (aux_sym_8270 (aux_sym_8270^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 9000 := by decide) : aux_sym_2504 (m + 1) 0 X := fun G _ l =>
  h _ G (aux_lem_28081 a) le_rfl (by have := (aux_lem_32808 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem aux_lem_19084 (h : aux_sym_2504 m i auxDef_11663) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 9000 := by decide) : auxDef_11663 aux_sym_849 :=
  (h _ (aux_lem_28081 a.1) le_rfl).imp fun _ n => aux_lem_20285 n fun R r => (aux_sym_9607 a.1 b R r).trans (ack_mono_left R (by omega))
theorem aux_le_lem_1804 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 9000 := by decide) (R : ℕ) (r : aux_sym_6058 R) :
    aux_sym_8270^[i] F R ≤ ack 18 R := e ▸ (aux_sym_9607 a.1 b R r).trans (ack_mono_left R (by omega))
theorem aux_sym_8537 (G : Sc) : aux_sym_8270^[5] G = aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 G)))) := by rw [Function.iterate_succ_apply', aux_sym_6145]
theorem aux_sym_9517 (G : Sc) : aux_sym_8270^[6] G = aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 G))))) := by rw [Function.iterate_succ_apply', aux_sym_8537]
def aux_sym_3033 (k : ℕ) (F : Sc) : Prop := ∀ R, A k R ≤ F R
theorem aux_sym_9029 {k : ℕ} (g : AuxStruct114 F) (h : k ≤ 9 := by decide) : aux_sym_3033 k F := fun R => (AuxNs4961.aux_le_lem_8047 h).trans (g.le R)
theorem aux_sym_8568 {k : ℕ} (g : AuxStruct114 F) (h : k ≤ 882 := by decide) : aux_sym_3033 k (aux_sym_8270 F) := fun R =>
  (((aux_decl_43 6).iterate k) (aux_le_lem_12 g R)).trans (aux_le_lem_9636 g h)
end aux_sym_4729.J
