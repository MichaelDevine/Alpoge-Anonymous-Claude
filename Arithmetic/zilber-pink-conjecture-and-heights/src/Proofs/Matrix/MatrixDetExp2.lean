import Mathlib

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace aux_sym_4729.T
open Finset

class Sc where
  F : ℕ → ℕ
  mono : Monotone F
  le : ∀ R, ack 6 R ≤ F R
def aux_sym_8743 [Sc] (k R : ℕ) : ℕ := Sc.F^[k] R
structure AuxStruct232 where
  p : ℕ → Prop
  mono : ∀ {R R'}, p R → R ≤ R' → p R'
class AuxNs302 (α : Type*) where
  aux_sym_10453 : α → AuxStruct232
def aux_sym_10453 {α : Type*} [AuxNs302 α] (x : α) : AuxStruct232 := AuxNs302.aux_sym_10453 x
def AuxStruct232.aux_decl_400 (S T : AuxStruct232) : AuxStruct232 := ⟨fun R => S.p R ∧ T.p R, fun h l => ⟨S.mono h.1 l, T.mono h.2 l⟩⟩
def AuxStruct232.top : AuxStruct232 := ⟨fun _ => True, fun _ _ => trivial⟩
def AuxStruct232.all {ι : Sort*} (T : ι → AuxStruct232) : AuxStruct232 := ⟨fun R => ∀ i, (T i).p R, fun h l i => (T i).mono (h i) l⟩
def AuxStruct232.aux_decl_157 (p : ℕ → Prop) : AuxStruct232 := ⟨fun R => ∃ R' ≤ R, p R', fun ⟨r, a, b⟩ l => ⟨r, a.trans l, b⟩⟩
class AuxStruct101 (S T : AuxStruct232) : Prop where
  le : ∀ R, S.p R → T.p R
class aux_sym_7859 (a b : Bool) : Prop where
  eq : a = b
instance (a : Bool) : aux_sym_7859 a a := ⟨rfl⟩
class Le (j k : ℕ) : Prop where
  le : j ≤ k
class aux_sym_7172 (j : ℕ) : Prop
instance (priority := 10) (j : ℕ) : aux_sym_7172 j := ⟨⟩
instance (i j : ℕ) [aux_sym_7172 i] [aux_sym_7172 j] : aux_sym_7172 (Nat.add i j) := ⟨⟩
instance {j k : ℕ} [aux_sym_7172 j] [aux_sym_7172 k] [h : aux_sym_7859 (Nat.ble j k) true] : Le j k := ⟨Nat.le_of_ble_eq_true h.eq⟩
class aux_sym_5898 (j m : ℕ) : Prop where
  le : j ≤ m
class AuxNs5826 (j m : ℕ) (n : outParam ℕ) : Prop where
  le : j ≤ n * m
section
variable {i j k m n c d : ℕ}
instance [aux_sym_7172 j] : aux_sym_7172 (Nat.mul n j) := ⟨⟩
instance : aux_sym_5898 j j := ⟨le_rfl⟩
instance [h : aux_sym_7859 (Nat.ble j m) true] : aux_sym_5898 j m := ⟨Nat.le_of_ble_eq_true h.eq⟩
instance [h : aux_sym_5898 j m] : aux_sym_5898 j (Nat.add m i) := ⟨h.le.trans (m.le_add_right i)⟩
instance [h : aux_sym_5898 j m] : aux_sym_5898 j (Nat.add i m) := ⟨h.le.trans (m.le_add_left i)⟩
instance [x : AuxNs5826 i m c] [y : AuxNs5826 j m d] : AuxNs5826 (Nat.add i j) m (Nat.add c d) := ⟨(Nat.add_le_add x.le y.le).trans (Nat.add_mul c d m).ge⟩
instance [x : AuxNs5826 j m c] : AuxNs5826 (Nat.mul n j) m (Nat.mul n c) := ⟨(Nat.mul_le_mul_left n x.le).trans (Nat.mul_assoc n c m).ge⟩
instance [h : aux_sym_5898 j m] : AuxNs5826 j m 1 := ⟨h.le.trans (one_mul m).ge⟩
instance (priority := 10) [aux_sym_7172 j] [x : AuxNs5826 j m c] [h : aux_sym_7859 (Nat.ble c n) true] : Le j (Nat.mul n m) :=
  ⟨x.le.trans (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h.eq))⟩
end
abbrev aux_sym_326 (h : ℕ) : ℕ := Nat.pow (Nat.pow 10 100) h
instance AuxStruct101.self {S : AuxStruct232} : AuxStruct101 S S := ⟨fun _ => id⟩
instance AuxStruct101.aux_decl_90 {S T U : AuxStruct232} [x : AuxStruct101 S T] : AuxStruct101 (S.aux_decl_400 U) T := ⟨fun R s => x.le R s.1⟩
instance AuxStruct101.snd {S T U : AuxStruct232} [x : AuxStruct101 S T] : AuxStruct101 (U.aux_decl_400 S) T := ⟨fun R s => x.le R s.2⟩
section
variable [Sc]
class aux_sym_6738 (S T : AuxStruct232) (k : ℕ) : Prop where
  le : ∀ R, S.p R → T.p (aux_sym_8743 k R)
class aux_sym_5701 (S T : AuxStruct232) (k : outParam ℕ) : Prop where
  le : ∀ R, S.p R → T.p (aux_sym_8743 k R)
inductive aux_sym_2678 {β : Type*} (S : AuxStruct232) (k : ℕ) (F : β → AuxStruct232) (P : β → Prop) : Prop
  | intro (c : β) [b : aux_sym_6738 S (F c) k] (h : P c)

variable {S T U V : AuxStruct232} {i j k a b R R' : ℕ} {α β : Type*}
theorem aux_eq_lem_5506 (i j R : ℕ) : aux_sym_8743 (i + j) R = aux_sym_8743 i (aux_sym_8743 j R) := Function.iterate_add_apply _ _ _ _
theorem aux_le_lem_2368 (k R : ℕ) : R ≤ aux_sym_8743 k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le.trans (Sc.le n)) k R
theorem aux_lem_29977 (h : j ≤ k) (h' : R ≤ R') : aux_sym_8743 j R ≤ aux_sym_8743 k R' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (Sc.mono.iterate j h').trans (aux_eq_lem_5506 d j R' ▸ aux_le_lem_2368 d _)
theorem aux_sym_7269 (M : ℕ) : (M + 2) ^ (M + 2) ≤ aux_sym_8743 1 M ∧ 250 ≤ aux_sym_8743 1 M := by
  have h : _ < ack 6 M := (ack_ack_lt_ack_max_add_two 3 3 M).trans_le (ack_mono_left M (show max 3 3 + 2 ≤ 6 by decide))
  have e : 8 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right two_pos (show 3 ≤ M + 3 by omega)
  have s : ∀ n, (n + 2) * (n + 2) + 1 ≤ 2 ^ (n + 3) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)] at h
  have u := Nat.pow_le_pow_right two_pos (s M)
  have v := Nat.pow_le_pow_right two_pos e
  have w := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M + 2)).le (M + 2)
  rw [← pow_mul] at w
  rw [pow_succ] at u
  exact ⟨le_trans (by omega) (Sc.le M), le_trans (by omega) (Sc.le M)⟩
theorem aux_sym_5701.aux_sym_9211 (h : ∀ R, T.p R → U.p R) [x : aux_sym_5701 S T i] : aux_sym_5701 S U i := ⟨fun R s => h _ (x.le R s)⟩
theorem aux_sym_5701.up (h : ∀ R, T.p R → U.p ((R + 2) ^ (R + 2))) [x : aux_sym_5701 S T i] : aux_sym_5701 S U (Nat.add 1 i) :=
  ⟨fun R s => U.mono (h _ (x.le R s)) ((aux_sym_7269 _).1.trans_eq (aux_eq_lem_5506 1 i R).symm)⟩
instance (priority := 50) aux_sym_6738.aux_decl_157 [aux_sym_7859 (Nat.ble k k) true] [x : aux_sym_5701 S T j] [Le j k] : aux_sym_6738 S T k := ⟨fun R s => T.mono (x.le R s) (aux_lem_29977 Le.le le_rfl)⟩
instance (priority := 100) aux_sym_5701.aux_decl_256 [x : aux_sym_6738 U T i] [y : aux_sym_5701 S U j] : aux_sym_5701 S T (Nat.add i j) :=
  ⟨fun R s => T.mono (x.le _ (y.le R s)) (aux_eq_lem_5506 i j R).ge⟩
instance (priority := 2000) aux_sym_5701.self [x : AuxStruct101 S T] : aux_sym_5701 S T 0 := ⟨x.le⟩
instance aux_sym_5701.top : aux_sym_5701 S .top 0 := ⟨fun _ _ => trivial⟩
instance aux_sym_5701.aux_decl_400 [x : aux_sym_5701 S T i] [y : aux_sym_5701 S U j] : aux_sym_5701 S (T.aux_decl_400 U) (Nat.add i j) :=
  ⟨fun R s => ⟨T.mono (x.le R s) (aux_lem_29977 (i.le_add_right j) le_rfl), U.mono (y.le R s) (aux_lem_29977 (j.le_add_left i) le_rfl)⟩⟩
theorem aux_sym_5701.aux_sym_3485 (h : ∀ R, T.p R → U.p R → V.p ((R + 2) ^ (R + 2))) [aux_sym_5701 S T i] [aux_sym_5701 S U j] : aux_sym_5701 S V (Nat.add 1 (Nat.add i j)) :=
  .up (T := T.aux_decl_400 U) fun R s => h R s.1 s.2
theorem aux_sym_6738.mono (x : aux_sym_6738 S T j) (h : j ≤ k) : aux_sym_6738 S T k := ⟨fun R s => T.mono (x.le R s) (aux_lem_29977 h le_rfl)⟩
instance (priority := 40) aux_sym_6738.aux_sym_353 [aux_sym_7859 (Nat.ble a a) true] [x : aux_sym_5701 S T j] [Le j (Nat.mul a k)] : aux_sym_6738 S T (Nat.mul a k) :=
  aux_sym_6738.mono ⟨x.le⟩ Le.le
class Ext (S U T V : AuxStruct232) : Prop where
  aux_sym_2926 : ∀ {i}, aux_sym_5701 S U i → aux_sym_5701 T V i
instance : Ext S U S U := ⟨id⟩
instance {W : AuxStruct232} [e : Ext S U T V] : Ext S U (W.aux_decl_400 T) (W.aux_decl_400 V) := ⟨fun x => ⟨fun R s => ⟨W.mono s.1 (aux_le_lem_2368 _ R), (e.aux_sym_2926 x).le R s.2⟩⟩⟩

namespace aux_sym_2678
variable {F : β → AuxStruct232} {P Q : β → Prop}
theorem ex (h : aux_sym_2678 S k F P) : ∃ c, aux_sym_6738 S (F c) k ∧ P c := by obtain ⟨c, h⟩ := h; exact ⟨c, inferInstance, h⟩
theorem aux_sym_6542 (h : aux_sym_2678 S k F P) : ∃ c, P c := h.ex.imp fun _ => And.right
theorem elim {q : Prop} (h : aux_sym_2678 S k F P) (f : ∀ c, P c → [aux_sym_6738 S (F c) k] → q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem aux_lem_508 (h : aux_sym_2678 T i F P) (f : ∀ c, P c → Q c) [aux_sym_5701 S T j] [Le (Nat.add i j) k] : aux_sym_2678 S k F Q := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := aux_sym_6738.mono ⟨(aux_sym_5701.aux_decl_256 (U := T) (i := i)).le⟩ Le.le) (f c h)
theorem up (h : aux_sym_2678 S j F P) [Le j k] : aux_sym_2678 S k F P := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := aux_sym_6738.mono (j := j) inferInstance Le.le) h
theorem lift (h : aux_sym_2678 V j F P) (x : aux_sym_5701 S U i) [e : Ext S U T V] [Le (Nat.add j i) k] : aux_sym_2678 T k F P := have := e.aux_sym_2926 x; h.aux_lem_508 fun _ h => h
theorem imp' (h : aux_sym_2678 S k F P) (f : ∀ c, P c → [aux_sym_6738 S (F c) k] → Q c) : aux_sym_2678 S k F Q := by obtain ⟨c, h⟩ := h; exact ⟨c, f c h⟩
def choose (h : aux_sym_2678 S k F P) : β := h.ex.choose
theorem aux_lem_214 (h : aux_sym_2678 S k F P) : P h.choose := h.ex.choose_spec.2
instance (h : aux_sym_2678 T i F P) : aux_sym_6738 T (F h.choose) i := h.ex.choose_spec.1
theorem aux_decl_157 (o : ∃ c, P c) (h : ∀ R, S.p R → ∃ c, (F c).p (aux_sym_8743 k R) ∧ P c) : aux_sym_2678 S k F P := by
  classical
  by_cases e : ∃ R, S.p R
  · obtain ⟨c, b, h⟩ := h _ (Nat.find_spec e)
    exact .intro c (b := ⟨fun R s => (F c).mono b (aux_lem_29977 le_rfl (Nat.find_min' e s))⟩) h
  · exact o.elim fun c h => .intro c (b := ⟨fun R s => (e ⟨R, s⟩).elim⟩) h
theorem aux_sym_249 (h : aux_sym_2678 S k F P) (s : S.p R) : ∃ c, (F c).p (aux_sym_8743 k R) ∧ P c := h.ex.imp fun _ h => ⟨h.1.le R s, h.2⟩
end aux_sym_2678
end

variable {S T U V : AuxStruct232} {i j k a b R R' : ℕ} {α β : Type*}
instance : AuxNs302 ℕ := ⟨fun a => ⟨(a ≤ ·), le_trans⟩⟩
instance : AuxNs302 ℤ := ⟨fun a => aux_sym_10453 a.natAbs⟩
instance : AuxNs302 ℚ := ⟨fun a => (aux_sym_10453 a.num).aux_decl_400 (aux_sym_10453 a.den)⟩
instance : AuxNs302 ℝ := ⟨fun x => ⟨fun R => |x| ≤ R, fun h l => h.trans (Nat.cast_le.2 l)⟩⟩
instance (n : ℕ) : AuxNs302 (Fin n) := ⟨fun _ => .top⟩
instance [AuxNs302 β] : AuxNs302 (α → β) := ⟨fun f => .all fun i => aux_sym_10453 (f i)⟩
instance {α' : Type*} [AuxNs302 β] : AuxNs302 (Matrix α α' β) := ⟨fun f => .all fun i => .all fun j => aux_sym_10453 (f i j)⟩
instance [AuxNs302 α] [AuxNs302 β] : AuxNs302 (α × β) := ⟨fun x => (aux_sym_10453 x.1).aux_decl_400 (aux_sym_10453 x.2)⟩
instance [AuxNs302 α] : AuxNs302 (Finset α) := ⟨fun s => (aux_sym_10453 s.card).aux_decl_400 (.all fun x : s => aux_sym_10453 x.1)⟩
def aux_sym_9554 (x : ℝ) : AuxStruct232 := aux_sym_10453 x⁻¹
theorem aux_sym_9569 (R : ℕ) : R + R ≤ (R + 2) ^ (R + 2) ∧ R * R ≤ (R + 2) ^ (R + 2) ∧ R + 1 ≤ (R + 2) ^ (R + 2) := by
  have := Nat.pow_le_pow_right (show 0 < R + 2 by omega) (show 2 ≤ R + 2 by omega)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem aux_sym_6826 (h : a ≤ R + 2) (h' : b ≤ R) : a ^ b ≤ (R + 2) ^ (R + 2) :=
  (Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (by omega) (by omega))
def AuxStruct302 (s : Finset α) (f : α → ℕ) : AuxStruct232 := (aux_sym_10453 s.card).aux_decl_400 (.all fun x : s => aux_sym_10453 (f x))
variable [Sc]
namespace aux_sym_5701
instance (priority := 1500) aux_lem_283 [h : aux_sym_7859 (Nat.ble a (Nat.pow 2 250)) true] : aux_sym_5701 S (aux_sym_10453 a) 2 := ⟨fun R _ => show a ≤ _ from
  ((Nat.le_of_ble_eq_true h.eq).trans (aux_sym_6826 (a := 2) (by omega) (aux_sym_7269 R).2)).trans ((aux_sym_7269 _).1.trans_eq (aux_eq_lem_5506 1 1 R).symm)⟩
section
variable [aux_sym_5701 S (aux_sym_10453 a) i]
instance aux_decl_289 : aux_sym_5701 S (aux_sym_10453 a.succ) (Nat.add 1 i) := up (T := aux_sym_10453 a) fun R h => (Nat.succ_le_succ h).trans (aux_sym_9569 R).2.2
instance aux_sym_60 : aux_sym_5701 S (aux_sym_10453 (a - b)) i := aux_sym_9211 (T := aux_sym_10453 a) fun _ h => (Nat.sub_le a b).trans h
instance aux_decl_448 : aux_sym_5701 S (aux_sym_10453 (a / b)) i := aux_sym_9211 (T := aux_sym_10453 a) fun _ h => (Nat.div_le_self a b).trans h
instance aux_sym_111 : aux_sym_5701 S (aux_sym_10453 a.factorial) (Nat.add 1 i) := up (T := aux_sym_10453 a) fun _ h => (Nat.factorial_le_pow a).trans (aux_sym_6826 (le_add_right h) h)
instance h_step_53139 : aux_sym_5701 S (aux_sym_10453 (a.choose b)) (Nat.add 1 i) := up (T := aux_sym_10453 a) fun _ h => (Nat.choose_le_two_pow a b).trans (aux_sym_6826 (by omega) h)
instance eq_of_complex_lem_7 : aux_sym_5701 S (aux_sym_10453 (range a)) i := aux_sym_9211 (T := aux_sym_10453 a) fun _ h => ⟨(card_range a).trans_le h, fun x => (mem_range.1 x.2).le.trans h⟩
instance aux_sym_2132 : aux_sym_5701 S (aux_sym_10453 (Fintype.card (Fin a))) i := aux_sym_9211 (T := aux_sym_10453 a) fun _ h => (Fintype.card_fin a).trans_le h
instance aux_sym_364 : aux_sym_5701 S (aux_sym_10453 (a : ℤ)) i := aux_sym_9211 (T := aux_sym_10453 a) fun _ h => h
instance aux_sym_267 : aux_sym_5701 S (aux_sym_10453 (a : ℝ)) i := aux_sym_9211 (T := aux_sym_10453 a) fun _ h => (Nat.abs_cast a).trans_le (Nat.cast_le.2 h)
instance aux_sym_1168 [a.AtLeastTwo] : aux_sym_5701 S (aux_sym_10453 (no_index (OfNat.ofNat a : ℝ))) i := aux_sym_267
variable [aux_sym_5701 S (aux_sym_10453 b) j]
instance add : aux_sym_5701 S (aux_sym_10453 (a + b)) (Nat.add 1 (Nat.add i j)) := aux_sym_3485 (T := aux_sym_10453 a) (U := aux_sym_10453 b) fun R h h' => (Nat.add_le_add h h').trans (aux_sym_9569 R).1
instance mul : aux_sym_5701 S (aux_sym_10453 (a * b)) (Nat.add 1 (Nat.add i j)) := aux_sym_3485 (T := aux_sym_10453 a) (U := aux_sym_10453 b) fun R h h' => (Nat.mul_le_mul h h').trans (aux_sym_9569 R).2.1
instance pow : aux_sym_5701 S (aux_sym_10453 (a ^ b)) (Nat.add 1 (Nat.add i j)) := aux_sym_3485 (T := aux_sym_10453 a) (U := aux_sym_10453 b) fun _ h => aux_sym_6826 (le_add_right h)
instance aux_sym_4537 : aux_sym_5701 S (aux_sym_10453 (max a b)) (Nat.add i j) := aux_sym_9211 (T := (aux_sym_10453 a).aux_decl_400 (aux_sym_10453 b)) fun _ h => max_le h.1 h.2
instance h_step_7 : aux_sym_5701 S (aux_sym_10453 (a.lcm b)) (Nat.add 1 (Nat.add i j)) := aux_decl_448
instance aux_lem_591 {c : Prop} [Decidable c] : aux_sym_5701 S (aux_sym_10453 (if c then a else b)) (Nat.add i j) :=
  aux_sym_9211 (T := (aux_sym_10453 a).aux_decl_400 (aux_sym_10453 b)) fun _ h => by split_ifs; exacts [h.1, h.2]
end
instance h_step_40365 {z : ℤ} [x : aux_sym_5701 S (aux_sym_10453 z) i] : aux_sym_5701 S (aux_sym_10453 z.natAbs) i := x
instance h_step_52813 {z : ℤ} [aux_sym_5701 S (aux_sym_10453 z) i] : aux_sym_5701 S (aux_sym_10453 z.toNat) i := aux_sym_9211 (T := aux_sym_10453 z) fun R (h : z.natAbs ≤ R) => show z.toNat ≤ R by omega
instance aux_eq_lem_7851 {z : ℤ} [aux_sym_5701 S (aux_sym_10453 z) i] : aux_sym_5701 S (aux_sym_10453 (-z)) i := aux_sym_9211 (T := aux_sym_10453 z) fun _ h => z.natAbs_neg.trans_le h
instance h_step_30710 {z : ℤ} [aux_sym_5701 S (aux_sym_10453 z) i] : aux_sym_5701 S (aux_sym_10453 |z|) i := aux_sym_9211 (T := aux_sym_10453 z) fun _ h => z.natAbs_abs.trans_le h
instance aux_sym_7340 {z w : ℤ} [aux_sym_5701 S (aux_sym_10453 (z.natAbs + w.natAbs)) i] : aux_sym_5701 S (aux_sym_10453 (z + w)) i :=
  aux_sym_9211 (T := aux_sym_10453 (z.natAbs + w.natAbs)) fun _ h => (z.natAbs_add_le w).trans h
instance aux_lem_1546 {z w : ℤ} [aux_sym_5701 S (aux_sym_10453 (z.natAbs * w.natAbs)) i] : aux_sym_5701 S (aux_sym_10453 (z * w)) i :=
  aux_sym_9211 (T := aux_sym_10453 (z.natAbs * w.natAbs)) fun _ h => (z.natAbs_mul w).trans_le h
instance aux_lem_492 {z : ℤ} [aux_sym_5701 S (aux_sym_10453 (z.natAbs ^ a)) i] : aux_sym_5701 S (aux_sym_10453 (z ^ a)) i := aux_sym_9211 (T := aux_sym_10453 (z.natAbs ^ a)) fun _ h => (z.natAbs_pow a).trans_le h
instance det {M : Matrix (Fin a) (Fin a) ℤ} [aux_sym_5701 S (aux_sym_10453 a) i] [aux_sym_5701 S (aux_sym_10453 M) j] : aux_sym_5701 S (aux_sym_10453 M.det) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  have : aux_sym_5701 S ⟨fun R => M.det.natAbs ≤ R * R, fun h l => h.trans (Nat.mul_le_mul l l)⟩ (Nat.add 1 (Nat.add i j)) :=
    aux_sym_3485 (T := aux_sym_10453 a) (U := aux_sym_10453 M) fun R h h' => by
      have := Matrix.det_le (A := M) (abv := .abs) (x := R) fun x y => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h' x y))
      rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
      exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul ((Nat.factorial_le_pow a).trans (aux_sym_6826 (le_add_right h) h))
        (aux_sym_6826 (a := R) (by omega) h))
  up (x := this) fun R h => le_trans h (aux_sym_9569 R).2.1
instance den {q : ℚ} [aux_sym_5701 S (aux_sym_10453 q) i] : aux_sym_5701 S (aux_sym_10453 q.den) i := aux_sym_9211 (T := aux_sym_10453 q) fun _ h => h.2
instance aux_sym_373 {q : ℚ} [aux_sym_5701 S (aux_sym_10453 q) i] : aux_sym_5701 S (aux_sym_10453 q.num) i := aux_sym_9211 (T := aux_sym_10453 q) fun _ h => h.1
instance card [AuxNs302 α] {s : Finset α} [aux_sym_5701 S (aux_sym_10453 s) i] : aux_sym_5701 S (aux_sym_10453 s.card) i := aux_sym_9211 (T := aux_sym_10453 s) fun _ h => h.1
instance (priority := 60) aux_sym_387 [AuxNs302 β] {f : α → β} {x : α} [aux_sym_5701 S (aux_sym_10453 f) i] : aux_sym_5701 S (aux_sym_10453 (f x)) i := aux_sym_9211 (T := aux_sym_10453 f) fun _ h => h x
instance (priority := 60) h_step_13913 {α' : Type*} [AuxNs302 β] {f : Matrix α α' β} {x y} [aux_sym_5701 S (aux_sym_10453 f) i] : aux_sym_5701 S (aux_sym_10453 (f x y)) i :=
  aux_sym_9211 (T := aux_sym_10453 f) fun _ h => h x y
instance aux_sym_352 [AuxNs302 α] [AuxNs302 β] {x : α} {y : β} [aux_sym_5701 S (aux_sym_10453 x) i] [aux_sym_5701 S (aux_sym_10453 y) j] : aux_sym_5701 S (aux_sym_10453 (x, y)) (Nat.add i j) := aux_sym_5701.aux_decl_400
instance aux_decl_90 [AuxNs302 α] [AuxNs302 β] {x : α × β} [aux_sym_5701 S (aux_sym_10453 x) i] : aux_sym_5701 S (aux_sym_10453 x.1) i := aux_sym_9211 (T := aux_sym_10453 x) fun _ h => h.1
instance snd [AuxNs302 α] [AuxNs302 β] {x : α × β} [aux_sym_5701 S (aux_sym_10453 x) i] : aux_sym_5701 S (aux_sym_10453 x.2) i := aux_sym_9211 (T := aux_sym_10453 x) fun _ h => h.2
variable {s : Finset α} {f : α → ℕ}
instance aux_sym_425 [AuxNs302 α] [x : aux_sym_5701 S (aux_sym_10453 s) i] [y : ∀ z, aux_sym_5701 (S.aux_decl_400 (aux_sym_10453 z)) (aux_sym_10453 (f z)) j] : aux_sym_5701 S (AuxStruct302 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(x.le R h).1.trans (aux_lem_29977 (i.le_add_left j) le_rfl), fun z => ((y z).le _ ⟨S.mono h (aux_le_lem_2368 i R), (x.le R h).2 z⟩).trans (aux_eq_lem_5506 j i R).ge⟩⟩
instance h_step_36667 [Fintype α] [x : aux_sym_5701 S (aux_sym_10453 (Fintype.card α)) i] [y : ∀ z, aux_sym_5701 S (aux_sym_10453 (f z)) j] : aux_sym_5701 S (AuxStruct302 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(card_le_univ s).trans ((x.le R h).trans (aux_lem_29977 (i.le_add_left j) le_rfl)), fun z => ((y z).le R h).trans
    (aux_lem_29977 (j.le_add_right i) le_rfl)⟩⟩
section
variable [aux_sym_5701 S (AuxStruct302 s f) i]
instance aux_sym_39 : aux_sym_5701 S (aux_sym_10453 (∑ x ∈ s, f x)) (Nat.add 1 i) := up (T := AuxStruct302 s f) fun R h =>
  (sum_le_card_nsmul s f R fun x m => h.2 ⟨x, m⟩).trans ((Nat.mul_le_mul_right R h.1).trans (aux_sym_9569 R).2.1)
instance aux_decl_100 : aux_sym_5701 S (aux_sym_10453 (∏ x ∈ s, f x)) (Nat.add 1 i) := up (T := AuxStruct302 s f) fun R h =>
  (prod_le_pow_card s f R fun x m => h.2 ⟨x, m⟩).trans (aux_sym_6826 (by omega) h.1)
omit [aux_sym_5701 S (AuxStruct302 s f) i] in
instance complex_sum_aux {g : α → ℤ} [aux_sym_5701 S (aux_sym_10453 (∑ x ∈ s, (g x).natAbs)) j] : aux_sym_5701 S (aux_sym_10453 (∑ x ∈ s, g x)) j :=
  aux_sym_9211 (T := aux_sym_10453 (∑ x ∈ s, (g x).natAbs)) fun _ h => (Int.natAbs_sum_le s g).trans h
instance aux_decl_213 : aux_sym_5701 S (aux_sym_10453 (s.sup f)) i := aux_sym_9211 (T := AuxStruct302 s f) fun _ h => Finset.sup_le fun x m => h.2 ⟨x, m⟩
end
variable {x y : ℝ}
instance aux_sym_6612 : aux_sym_5701 S (aux_sym_10453 (0 : ℝ)) 0 := ⟨fun R _ => abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance aux_decl_167 : aux_sym_5701 S (aux_sym_10453 (1 : ℝ)) 2 := Nat.cast_one (R := ℝ) ▸ aux_sym_267
instance aux_eq_lem_9693 [h : aux_sym_5701 S (aux_sym_9554 x) i] : aux_sym_5701 S (aux_sym_10453 x⁻¹) i := h
instance aux_decl_292 : aux_sym_5701 S (aux_sym_9554 (a : ℝ)) 2 := aux_sym_9211 (T := aux_sym_10453 (1 : ℝ)) fun _ h => le_trans (by
  rw [abs_one, abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one a) h
instance aux_sym_5243 [a.AtLeastTwo] : aux_sym_5701 S (aux_sym_9554 (no_index (OfNat.ofNat a))) 2 := aux_decl_292
instance aux_decl_269 : aux_sym_5701 S (aux_sym_9554 1) 2 := Nat.cast_one (R := ℝ) ▸ aux_decl_292
section
variable [h : aux_sym_5701 S (aux_sym_10453 x) i]
instance aux_lem_32772 : aux_sym_5701 S (aux_sym_9554 x⁻¹) i := (congrArg (aux_sym_5701 S · i) (congrArg aux_sym_10453 (inv_inv x))).mpr h
instance h_step_6446 : aux_sym_5701 S (aux_sym_10453 (-x)) i := aux_sym_9211 (T := aux_sym_10453 x) fun _ h => (abs_neg x).trans_le h
instance h_step_52905 : aux_sym_5701 S (aux_sym_10453 |x|) i := aux_sym_9211 (T := aux_sym_10453 x) fun _ h => (abs_abs x).trans_le h
instance aux_sym_145 : aux_sym_5701 S (aux_sym_10453 ⌈x⌉₊) i := aux_sym_9211 (T := aux_sym_10453 x) fun _ h => Nat.ceil_le.2 ((le_abs_self x).trans h)
instance aux_lem_63 : aux_sym_5701 S (aux_sym_10453 ⌊x⌋₊) i := aux_sym_9211 (T := aux_sym_10453 ⌈x⌉₊) fun _ h => (Nat.floor_le_ceil x).trans h
instance aux_mem_lem_4 [aux_sym_5701 S (aux_sym_10453 b) j] : aux_sym_5701 S (aux_sym_10453 (x ^ b)) (Nat.add 1 (Nat.add i j)) := aux_sym_3485 (T := aux_sym_10453 x) (U := aux_sym_10453 b) fun R h h' =>
  (abs_pow x b).trans_le ((pow_le_pow_left₀ (abs_nonneg x) h b).trans (by exact_mod_cast aux_sym_6826 (by omega) h'))
instance exp : aux_sym_5701 S (aux_sym_10453 (Real.exp x)) (Nat.add 1 i) := up (T := aux_sym_10453 x) fun R h => (Real.abs_exp x).trans_le
  ((Real.exp_le_exp.2 ((le_abs_self x).trans h)).trans (by
    rw [← Real.exp_one_pow]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) R).trans ?_
    obtain rfl | r := R.eq_zero_or_pos
    · norm_num
    · exact_mod_cast aux_sym_6826 (by omega) le_rfl))
instance exp_lem_44 : aux_sym_5701 S (aux_sym_9554 (Real.exp x)) (Nat.add 1 i) := (congrArg (aux_sym_5701 S · _) (congrArg aux_sym_10453 (Real.exp_neg x))).mp exp
variable [aux_sym_5701 S (aux_sym_10453 y) j]
instance aux_sym_5744 : aux_sym_5701 S (aux_sym_10453 (x + y)) (Nat.add 1 (Nat.add i j)) := aux_sym_3485 (T := aux_sym_10453 x) (U := aux_sym_10453 y) fun R h h' =>
  (abs_add_le x y).trans ((add_le_add h h').trans (by exact_mod_cast (aux_sym_9569 R).1))
instance aux_sym_4187 : aux_sym_5701 S (aux_sym_10453 (x * y)) (Nat.add 1 (Nat.add i j)) := aux_sym_3485 (T := aux_sym_10453 x) (U := aux_sym_10453 y) fun R h h' =>
  (abs_mul x y).trans_le ((mul_le_mul h h' (abs_nonneg y) R.cast_nonneg).trans (by exact_mod_cast (aux_sym_9569 R).2.1))
instance h_step_41857 : aux_sym_5701 S (aux_sym_10453 (x - y)) (Nat.add 1 (Nat.add i j)) := (sub_eq_add_neg x y).symm ▸ aux_sym_5744
instance h_step_55903 : aux_sym_5701 S (aux_sym_10453 (max x y)) (Nat.add i j) := aux_sym_9211 (T := (aux_sym_10453 x).aux_decl_400 (aux_sym_10453 y)) fun _ h => (max_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
instance h_step_35772 : aux_sym_5701 S (aux_sym_10453 (min x y)) (Nat.add i j) := aux_sym_9211 (T := (aux_sym_10453 x).aux_decl_400 (aux_sym_10453 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end
instance aux_sym_9775 [aux_sym_5701 S (aux_sym_10453 x) i] [aux_sym_5701 S (aux_sym_9554 y) j] : aux_sym_5701 S (aux_sym_10453 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ aux_sym_4187
variable [aux_sym_5701 S (aux_sym_9554 x) i]
instance aux_sym_3829 [aux_sym_5701 S (aux_sym_10453 b) j] : aux_sym_5701 S (aux_sym_9554 (x ^ b)) (Nat.add 1 (Nat.add i j)) := (congrArg (aux_sym_5701 S · _) (congrArg aux_sym_10453 (inv_pow x b))).mp aux_mem_lem_4
instance aux_lem_571 [aux_sym_5701 S (aux_sym_9554 y) j] : aux_sym_5701 S (aux_sym_9554 (x * y)) (Nat.add 1 (Nat.add i j)) := (congrArg (aux_sym_5701 S · _) (congrArg aux_sym_10453 (mul_inv x y))).mpr aux_sym_4187
instance aux_sym_1514 [aux_sym_5701 S (aux_sym_10453 y) j] : aux_sym_5701 S (aux_sym_9554 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ aux_lem_571
instance mvpoly_poly_eq_zero_lem_16 [aux_sym_5701 S (aux_sym_9554 y) j] : aux_sym_5701 S (aux_sym_9554 (min x y)) (Nat.add i j) :=
  aux_sym_9211 (T := (aux_sym_9554 x).aux_decl_400 (aux_sym_9554 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end aux_sym_5701

example (f : ℕ → ℕ) [∀ d, aux_sym_6738 (aux_sym_10453 d) (aux_sym_10453 (f d)) (aux_sym_326 3)] (x : ℝ) [aux_sym_6738 (aux_sym_10453 a) (aux_sym_9554 x) (aux_sym_326 2)] :
    aux_sym_6738 ((aux_sym_10453 a).aux_decl_400 (aux_sym_10453 b)) (aux_sym_10453 (∑ d ∈ range (a + 1), f d * b.factorial + ⌈2 * (a : ℝ) ^ 3 / x + 1⌉₊)) (aux_sym_326 4) := inferInstance
theorem aux_lem_8112 {P Q : ℕ → Prop} (x : aux_sym_2678 S i aux_sym_10453 fun c => ∀ d ≥ c, P d) (y : aux_sym_2678 S j aux_sym_10453 fun c => ∀ d ≥ c, Q d) :
    aux_sym_2678 S (Nat.mul 50 (Nat.add (aux_sym_326 1) (Nat.add i j))) aux_sym_10453 fun c => ∀ d ≥ c, P d ∧ Q d := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  exact ⟨c + c', fun d h => ⟨x d (by omega), y d (by omega)⟩⟩
example {P : ℕ → Prop} (x : aux_sym_2678 S i aux_sym_10453 fun c => ∀ d ≥ c, P d) : aux_sym_2678 S (Nat.mul 2500 (Nat.add (aux_sym_326 2) i)) aux_sym_10453 fun c => ∀ d ≥ c, P d :=
  (aux_lem_8112 x x).aux_lem_508 fun _ h d e => (h d e).1
theorem aux_sym_6738.aux_sym_3724 (h : a ≤ b) : aux_sym_6738 (aux_sym_10453 b) (aux_sym_10453 a) 0 := ⟨fun _ e => h.trans e⟩
example {P : ℕ → Prop} (x : aux_sym_2678 S (aux_sym_326 3) aux_sym_10453 fun c => ∀ d ≥ c, P d) : aux_sym_2678 S (aux_sym_326 4) aux_sym_10453 fun c => ∀ d ≥ c, P d ∧ P d ∧ P d :=
  .up (by have y := x; exact aux_lem_8112 x (aux_lem_8112 y x))

end aux_sym_4729.T
