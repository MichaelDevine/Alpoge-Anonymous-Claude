import Proofs.General.AuxLemmas502

namespace AuxNs4304.aux_sym_223

open Finset

variable {H : ℕ → ℕ} {s x y z u v w i j k l m n : ℕ}

theorem aux_sym_8606.le (h : aux_sym_8606 H) (b : ℕ) : b ≤ H b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h.2 b)

theorem aux_sym_8606.aux_sym_3857 (h : aux_sym_8606 H) (o : i ≤ j) (b : ℕ) : H^[i] b ≤ H^[j] b :=
  Function.monotone_iterate_of_id_le h.le o b

class AuxNs345 (H : ℕ → ℕ) (s x : ℕ) (i : outParam ℕ) : Prop where
  le : aux_sym_8606 H → x ≤ H^[i] s

structure AuxNs1162 (H : ℕ → ℕ) (s i : ℕ) where
  val : ℕ
  level : AuxNs345 H s val i

attribute [instance] AuxNs1162.level

namespace AuxNs345

theorem aux_sym_224 (h : AuxNs345 H s x i) (o : i ≤ j) : AuxNs345 H s x j := ⟨fun g => (h.le g).trans (g.aux_sym_3857 o s)⟩

theorem aux_sym_363 (h : x ≤ s) : AuxNs345 H s x 0 := ⟨fun _ => h⟩

theorem aux_sym_302 [a : AuxNs345 H s x i] [b : AuxNs345 H s y j] (h : ∀ t, x ≤ t → y ≤ t → z ≤ (t + 2) ^ (t + 2)) :
    AuxNs345 H s z (max i j + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h _ ((a.aux_sym_224 (le_max_left i j)).le g) ((b.aux_sym_224 (le_max_right i j)).le g)).trans (g.2 _)⟩

theorem aux_le_lem_8548 (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)

instance add [AuxNs345 H s x i] [AuxNs345 H s y j] : AuxNs345 H s (no_index (x + y)) (max i j + 1) :=
  aux_sym_302 (x := x) (y := y) fun t _ _ => le_trans (by nlinarith) (aux_le_lem_8548 t)

instance mul [AuxNs345 H s x i] [AuxNs345 H s y j] : AuxNs345 H s (x * y) (max i j + 1) :=
  aux_sym_302 fun t a b => le_trans ((Nat.mul_le_mul a b).trans (by nlinarith)) (aux_le_lem_8548 t)

instance pow [AuxNs345 H s x i] [AuxNs345 H s y j] : AuxNs345 H s (x ^ y) (max i j + 1) :=
  aux_sym_302 (x := x) (y := y) fun t _ _ =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

instance aux_decl_18 [AuxNs345 H s x i] : AuxNs345 H s x.factorial (max i i + 1) :=
  ⟨fun g => x.factorial_le_pow.trans ((pow (x := x) (y := x)).le g)⟩

theorem aux_lem_11810 (h : x ≤ 10 ^ 4) : AuxNs345 H s x 2 := ⟨fun g => by
  have : 4 ≤ H s := (Nat.pow_le_pow_left (Nat.le_add_left 2 s) 2).trans ((aux_le_lem_8548 s).trans (g.2 s))
  exact h.trans (le_trans (by norm_num) ((g.2 4).trans (g.1 this)))⟩

instance : AuxNs345 H s 0 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 1 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 2 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 3 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 4 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 5 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 8 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 9 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 10 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 16 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 32 2 := aux_lem_11810 (by decide)
instance : AuxNs345 H s 48 2 := aux_lem_11810 (by decide)

instance aux_sym_39 {f : ℕ → ℕ} [a : AuxNs345 H s x i] [b : ∀ g : AuxNs1162 H s i, AuxNs345 H s (f g.val) j] :
    AuxNs345 H s (∑ g ∈ range x, f g) (max i j + 1) :=
  have : AuxNs345 H s (H^[j] s) j := ⟨fun _ => le_rfl⟩
  ⟨fun g => (sum_le_card_nsmul _ _ _ fun t o => (b ⟨t, ⟨fun _ => (mem_range.1 o).le.trans (a.le g)⟩⟩).le g).trans (by
    rw [card_range]
    exact (mul (x := x) (y := H^[j] s)).le g)⟩

instance sum_of_computable_list_lem {f : ℕ → ℕ} [AuxNs345 H s x i] [∀ g : AuxNs1162 H s i, AuxNs345 H s (f g.val) j] :
    AuxNs345 H s ((List.range x).map f).sum (max i j + 1) := aux_sym_39

theorem aux_sym_4025 (c : ℕ) (h : ∀ t, (∀ y j, j ≤ i → AuxNs345 H s y j → AuxNs345 H t y 0) → AuxNs345 H t x c) :
    AuxNs345 H s x (i + c) := ⟨fun g => by
  rw [add_comm, Function.iterate_add_apply]
  exact (h _ fun y j o a => aux_sym_363 ((a.aux_sym_224 o).le g)).le g⟩

variable [a : AuxNs345 H s x i] [b : AuxNs345 H s y j] [c : AuxNs345 H s z k] [d : AuxNs345 H s u l] [e : AuxNs345 H s v m]
  [f : AuxNs345 H s w n] {r q : ℕ}

variable (x)

include a in
theorem aux_sym_1834 (h : ∀ t [AuxNs345 H t x 0], AuxNs345 H t r q) : AuxNs345 H s r (i + q) :=
  aux_sym_4025 q fun t o => @h t (o _ _ le_rfl a)

variable (y)

include a b in
theorem lift₂ (h : ∀ t [AuxNs345 H t x 0] [AuxNs345 H t y 0], AuxNs345 H t r q) : AuxNs345 H s r (max i j + q) :=
  aux_sym_4025 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b)

variable (z)

include a b c in
theorem lift₃ (h : ∀ t [AuxNs345 H t x 0] [AuxNs345 H t y 0] [AuxNs345 H t z 0], AuxNs345 H t r q) :
    AuxNs345 H s r (max i (max j k) + q) :=
  aux_sym_4025 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c)

variable (u)

include a b c d in
theorem aux_lem_1835 (h : ∀ t [AuxNs345 H t x 0] [AuxNs345 H t y 0] [AuxNs345 H t z 0] [AuxNs345 H t u 0], AuxNs345 H t r q) :
    AuxNs345 H s r (max i (max j (max k l)) + q) :=
  aux_sym_4025 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d)

variable (v)

include a b c d e in
theorem aux_lem_6968 (h : ∀ t [AuxNs345 H t x 0] [AuxNs345 H t y 0] [AuxNs345 H t z 0] [AuxNs345 H t u 0] [AuxNs345 H t v 0], AuxNs345 H t r q) :
    AuxNs345 H s r (max i (max j (max k (max l m))) + q) := aux_sym_4025 q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)

variable (w)

include a b c d e f in
theorem aux_lem_14306 (h : ∀ t [AuxNs345 H t x 0] [AuxNs345 H t y 0] [AuxNs345 H t z 0] [AuxNs345 H t u 0] [AuxNs345 H t v 0] [AuxNs345 H t w 0],
    AuxNs345 H t r q) : AuxNs345 H s r (max i (max j (max k (max l (max m n)))) + q) := aux_sym_4025 q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)
    (o _ _ (by omega) f)

end AuxNs345

theorem AuxNs345.aux_sym_5424 (g : aux_sym_8606 H) (h : AuxNs345 H s x i) (o : AuxNs345 H s i j) (p : j ≤ 99) : x ≤ aux_sym_1727 H s :=
  (h.le g).trans (g.aux_sym_3857 ((o.aux_sym_224 p).le g) s)

theorem aux_sym_8606.aux_sym_5424 (g : aux_sym_8606 H) (b : ℕ) : H b ≤ aux_sym_1727 H b :=
  AuxNs345.aux_sym_5424 (i := 1) g ⟨fun _ => le_rfl⟩ inferInstance (by decide)

theorem aux_sym_8606.aux_sym_1727 (g : aux_sym_8606 H) : aux_sym_8606 (aux_sym_1727 H) :=
  ⟨fun _ _ o => (g.1.iterate _ o).trans (g.aux_sym_3857 (g.1.iterate 99 o) _), fun b => (g.2 b).trans (g.aux_sym_5424 b)⟩

theorem AuxNs345.iterate {A : Type} {F : A → A} {P : ℕ → A → Prop} {a : A} (c : ℕ) (zero : P i a)
    (succ : ∀ j b, i ≤ j → P j b → P (j + c) (F b)) (n : ℕ) : P (i + n * c) (F^[n] a) := by
  induction n with
  | zero => simpa using zero
  | succ n o => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact succ _ _ le_self_add o

class AuxNs117 (H : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  le : ∀ n d, C n d ≤ H (n + d)

instance (priority := 100) AuxNs345.aux_sym_42 {C : ℕ → ℕ → ℕ} [h : AuxNs117 H C] [AuxNs345 H s x i] [AuxNs345 H s y j] :
    AuxNs345 H s (C x y) (max i j + 1 + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h.le x y).trans (g.1 ((AuxNs345.add (x := x) (y := y)).le g))⟩

abbrev AuxNs1675 (H : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : Prop := AuxNs117 H fun k => AuxNs6749.bound (e k)

instance {e : ℕ → ℕ} [h : AuxNs1675 H fun _ => e] [a : AuxNs345 H s x i] : AuxNs345 H s (AuxNs6749.bound e x) (i + 1) :=
  ⟨fun g => by
    rw [Function.iterate_succ_apply']
    exact (h.le 0 x).trans (g.1 ((zero_add x).trans_le (a.le g)))⟩

theorem list_sum_eq_lem_2 (b k : ℕ) : ((listDef_27 b k).map List.length).sum = (2 * b + 1) ^ k * k := by
  have : (listDef_27 b k).length = (2 * b + 1) ^ k ∧ ∀ l ∈ listDef_27 b k, l.length = k := by
    unfold listDef_27
    induction k with
    | zero => simp
    | succ k o =>
      have e : (AuxNs1944.aux_sym_7730.aux_sym_4728 b).length = 2 * b + 1 := by simp [AuxNs1944.aux_sym_7730.aux_sym_4728]
      rw [Function.iterate_succ_apply']
      refine ⟨by simp [List.length_flatMap, e, o.1, pow_succ], ?_⟩
      simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨l, hl, x, -, rfl⟩
      simp [o.2 l hl]
  rw [List.sum_eq_length_nsmul _ k (List.forall_mem_map.2 this.2), List.length_map, this.1, smul_eq_mul]

theorem AuxNs117.bound {e : ℕ → ℕ → ℕ} [AuxNs117 H e] (g : aux_sym_8606 H) : AuxNs1675 (aux_sym_1727 H) e :=
  ⟨fun k n => by
    have a : AuxNs345 H (k + n) n 0 := .aux_sym_363 le_add_self
    refine (AuxNs345.iterate (P := fun j b => AuxNs345 H (k + n) b j) 16 a (fun j b _ _ => ?_) (n + 1)).aux_sym_5424 g
      inferInstance (by decide)
    have : AuxNs345 H (k + n) k j := (AuxNs345.aux_sym_363 le_self_add).aux_sym_224 j.zero_le
    exact max_self j ▸ AuxNs345.lift₂ b k fun _ => by
      unfold AuxNs6749.aux_sym_302
      exact .aux_sym_224 inferInstance (by decide)⟩

end AuxNs4304.aux_sym_223
