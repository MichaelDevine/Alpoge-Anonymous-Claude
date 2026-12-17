import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
namespace aux_sym_4729.J
abbrev Sc := ℕ → ℕ
def B (m : ℕ) : Sc := (ack m)^[9]
def aux_sym_2504 (m i : ℕ) (X : Sc → Prop) : Prop := ∀ F, AuxStruct114 F → B m ≤ F → X (aux_sym_8270^[i] F)
def AuxNs407 (X : Sc → Prop) : Prop := ∀ F G, (∀ R, F R ≤ G R) → X F → X G
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop}

theorem aux_le_lem_12 (g : AuxStruct114 F) (R : ℕ) : R ≤ F R := (AuxNs4961.aux_sym_151 le_rfl).trans (g.le R)
theorem aux_lem_28344 (g : AuxStruct114 F) {a b : ℕ} (h : a ≤ b) (R : ℕ) : F^[a] R ≤ F^[b] R := Function.monotone_iterate_of_id_le (aux_le_lem_12 g) h R
theorem aux_le_lem_7285 (g : AuxStruct114 F) (R : ℕ) : F R ≤ aux_sym_8270 F R := aux_lem_28344 g (a := 1) (by decide) R
theorem aux_lem_10807 (g : AuxStruct114 F) : AuxStruct114 (aux_sym_8270 F) := ⟨g.mono.iterate _, fun R => (g.le R).trans (aux_le_lem_7285 g R)⟩
theorem aux_lem_27188 (g : AuxStruct114 F) (i : ℕ) : AuxStruct114 (aux_sym_8270^[i] F) := by
  induction i with
  | zero => exact g
  | succ i h => rw [Function.iterate_succ_apply']; exact aux_lem_10807 h
theorem aux_sym_2349 (g : AuxStruct114 F) (i : ℕ) : F ≤ aux_sym_8270^[i] F := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply']; exact fun R => (h R).trans (aux_le_lem_7285 (aux_lem_27188 g i) R)
theorem aux_sym_233 (g : AuxStruct114 F) (R : ℕ) : 1 ≤ F R := ((ack_pos 6 _).trans_eq (AuxNs4961.aux_eq_lem_3028 (j := 8)).symm).trans_le (g.le R)
theorem aux_le_lem_2417 (g : AuxStruct114 F) (R : ℕ) : F R ≤ aux_sym_17 F R := aux_lem_28344 g (a := 1) (aux_sym_233 g R) R
theorem aux_lem_20590 (g : AuxStruct114 F) : AuxStruct114 (aux_sym_17 F) :=
  ⟨fun _ _ h => (aux_lem_28344 g (g.mono h) _).trans (g.mono.iterate _ h), fun R => (g.le R).trans (aux_le_lem_2417 g R)⟩
theorem aux_decl_43 (m : ℕ) : Monotone (ack m) := ack_mono_right m
theorem aux_le_lem_5486 (h : m ≤ m') : B m ≤ B m' := (aux_decl_43 m).iterate_le_of_le (fun R => ack_mono_left R h) 9
theorem aux_lem_28081 (h : 6 ≤ m) : AuxStruct114 (B m) := ⟨(aux_decl_43 m).iterate _, aux_le_lem_5486 h⟩
theorem aux_le_lem_9940 (m R : ℕ) : ack m R ≤ B m R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) (by decide : 1 ≤ 9) R

theorem aux_sym_2504.at (h : aux_sym_2504 m i X) (g : AuxStruct114 F) (l : B m' ≤ F) (i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : X (aux_sym_8270^[i'] F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Function.iterate_add_apply]
  exact h _ (aux_lem_27188 g k) (((aux_le_lem_5486 a).trans l).trans (aux_sym_2349 g k))
theorem aux_sym_2504.aux_decl_436 (k : ℕ) (h : ∀ F, AuxStruct114 F → B m ≤ F → X (aux_sym_8270^[k] (aux_sym_8270^[i] F))) : aux_sym_2504 m (k + i) X := fun F g l => by
  rw [Function.iterate_add_apply]; exact h F g l
theorem aux_sym_2504.aux_decl_399 (h : ∀ F, AuxStruct114 F → B m ≤ F → X (aux_sym_8270 (aux_sym_8270^[i] F))) : aux_sym_2504 m (1 + i) X := .aux_decl_436 1 h
theorem aux_sym_2504.aux_decl_131 (h : ∀ F, AuxStruct114 F → B m ≤ F → X (aux_sym_8270 (aux_sym_8270 (aux_sym_8270^[i] F)))) : aux_sym_2504 m (2 + i) X := .aux_decl_436 2 h
theorem aux_sym_2504.aux_sym_7098 (h : ∀ F, AuxStruct114 F → B m ≤ F → X (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270^[i] F))))) : aux_sym_2504 m (3 + i) X := .aux_decl_436 3 fun F g l => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]; exact h F g l

theorem aux_le_lem_4610 (m c R : ℕ) : (ack m)^[c] R ≤ ack (m + 1) (R + c) := by
  induction c with
  | zero => exact (lt_ack_right _ _).le
  | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact aux_decl_43 m h
theorem aux_lem_14892 (F : Sc) (i : ℕ) : aux_sym_8270^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, aux_sym_8270, pow_succ, Function.iterate_mul]
theorem aux_decl_751 (h : 6 ≤ m) (b : i ≤ 999) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((aux_decl_43 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem aux_sym_273 (h : 6 ≤ m) {x a b c : ℕ} (p : 3 ≤ x) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + b * c ≤ ack m x := by
  have := Nat.mul_le_mul hb hc
  have e : x ^ 3 ≤ ack m x := (Nat.pow_le_pow_right (by omega) p).trans ((AuxNs4961.aux_sym_212 x).trans (ack_mono_left x h))
  nlinarith
def Le (m j : ℕ) (F : Sc) : Prop := ∀ R, F R ≤ (ack m)^[j] R
theorem aux_sym_4912 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 3 (aux_sym_8270^[i] (B m)) := fun R => by
  have u := aux_decl_751 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [aux_lem_14892, B, ← Function.iterate_mul]
  exact (aux_le_lem_4610 ..).trans (aux_decl_43 _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (aux_sym_273 (by omega) w v u (by omega))))
theorem aux_lem_30292 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 5 (aux_sym_17 (aux_sym_8270^[i] (B m))) := fun R => by
  have t := aux_sym_4912 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (aux_decl_751 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold aux_sym_17
  generalize aux_sym_8270^[i] (B m) R = y at t
  rw [aux_lem_14892, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (aux_le_lem_4610 ..).trans (aux_decl_43 _ (aux_sym_273 (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem Le.B {j} (h : Le m j F) (a : j ≤ 9 := by decide) : F ≤ B m := fun R =>
  (h R).trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) a R)
theorem aux_lem_25700 (g : AuxStruct114 F) (h : F ≤ G) (k : ℕ) : aux_sym_8270^[k] F ≤ aux_sym_8270^[k] G := by
  rw [aux_lem_14892, aux_lem_14892]; exact g.mono.iterate_le_of_le h _
theorem aux_sym_2504.aux_sym_17 (M : AuxNs407 X) (k : ℕ) (h : AuxStruct114 (B m) → X (aux_sym_8270^[k] (aux_sym_17 (aux_sym_8270^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 999 := by decide) :
    aux_sym_2504 (m + 1) k X := fun _ _ l => M _ _ (aux_lem_25700 (aux_lem_20590 (aux_lem_27188 (aux_lem_28081 a) i)) ((aux_lem_30292 a b).B.trans l) k) (h (aux_lem_28081 a))
theorem fin (a : 6 ≤ m) (b : i ≤ 999) (R : ℕ) (h : aux_sym_6058 R) : aux_sym_8270^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (aux_sym_4912 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact aux_decl_43 _ (aux_decl_43 _ (aux_decl_43 _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
end aux_sym_4729.J
