import Proofs.CoreArithmetic.Closed2CoreArithmeticNs3170

namespace CoreArithmeticNs2522.Closed2

open Finset

variable {H : ℕ → ℕ} {s x y z u v w i j k l m n : ℕ}

theorem CoreArithmeticNs3170.le (h : CoreArithmeticNs3170 H) (b : ℕ) : b ≤ H b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h.2 b)

theorem CoreArithmeticNs3170.core_arithmetic_le_lem_2330 (h : CoreArithmeticNs3170 H) (o : i ≤ j) (b : ℕ) : H^[i] b ≤ H^[j] b :=
  Function.monotone_iterate_of_id_le h.le o b

class CoreArithmeticNs172 (H : ℕ → ℕ) (s x : ℕ) (i : outParam ℕ) : Prop where
  le : CoreArithmeticNs3170 H → x ≤ H^[i] s

structure Below (H : ℕ → ℕ) (s i : ℕ) where
  val : ℕ
  level : CoreArithmeticNs172 H s val i

attribute [instance] Below.level

namespace CoreArithmeticNs172

theorem core_arithmetic_le_lem_78 (h : CoreArithmeticNs172 H s x i) (o : i ≤ j) : CoreArithmeticNs172 H s x j := ⟨fun g => (h.le g).trans (g.core_arithmetic_le_lem_2330 o s)⟩

theorem ArtinGaloisStruct12 (h : x ≤ s) : CoreArithmeticNs172 H s x 0 := ⟨fun _ => h⟩

theorem matrix_linear_eq_lem_192 [a : CoreArithmeticNs172 H s x i] [b : CoreArithmeticNs172 H s y j] (h : ∀ t, x ≤ t → y ≤ t → z ≤ (t + 2) ^ (t + 2)) :
    CoreArithmeticNs172 H s z (max i j + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h _ ((a.core_arithmetic_le_lem_78 (le_max_left i j)).le g) ((b.core_arithmetic_le_lem_78 (le_max_right i j)).le g)).trans (g.2 _)⟩

theorem core_arithmetic_le_lem_5456 (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)

instance add [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j] : CoreArithmeticNs172 H s (no_index (x + y)) (max i j + 1) :=
  matrix_linear_eq_lem_192 (x := x) (y := y) fun t _ _ => le_trans (by nlinarith) (core_arithmetic_le_lem_5456 t)

instance mul [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j] : CoreArithmeticNs172 H s (x * y) (max i j + 1) :=
  matrix_linear_eq_lem_192 fun t a b => le_trans ((Nat.mul_le_mul a b).trans (by nlinarith)) (core_arithmetic_le_lem_5456 t)

instance pow [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j] : CoreArithmeticNs172 H s (x ^ y) (max i j + 1) :=
  matrix_linear_eq_lem_192 (x := x) (y := y) fun t _ _ =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

instance factorial_2 [CoreArithmeticNs172 H s x i] : CoreArithmeticNs172 H s x.factorial (max i i + 1) :=
  ⟨fun g => x.factorial_le_pow.trans ((pow (x := x) (y := x)).le g)⟩

theorem core_arithmetic_le_lem_2432 (h : x ≤ 10 ^ 4) : CoreArithmeticNs172 H s x 2 := ⟨fun g => by
  have : 4 ≤ H s := (Nat.pow_le_pow_left (Nat.le_add_left 2 s) 2).trans ((core_arithmetic_le_lem_5456 s).trans (g.2 s))
  exact h.trans (le_trans (by norm_num) ((g.2 4).trans (g.1 this)))⟩

instance : CoreArithmeticNs172 H s 0 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 1 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 2 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 3 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 4 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 5 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 8 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 9 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 10 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 16 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 32 2 := core_arithmetic_le_lem_2432 (by decide)
instance : CoreArithmeticNs172 H s 48 2 := core_arithmetic_le_lem_2432 (by decide)

instance core_arithmetic_prop_lem_8 {f : ℕ → ℕ} [a : CoreArithmeticNs172 H s x i] [b : ∀ g : Below H s i, CoreArithmeticNs172 H s (f g.val) j] :
    CoreArithmeticNs172 H s (∑ g ∈ range x, f g) (max i j + 1) :=
  have : CoreArithmeticNs172 H s (H^[j] s) j := ⟨fun _ => le_rfl⟩
  ⟨fun g => (sum_le_card_nsmul _ _ _ fun t o => (b ⟨t, ⟨fun _ => (mem_range.1 o).le.trans (a.le g)⟩⟩).le g).trans (by
    rw [card_range]
    exact (mul (x := x) (y := H^[j] s)).le g)⟩

instance linear_recurrence_eq_of_computable_lem_2 {f : ℕ → ℕ} [CoreArithmeticNs172 H s x i] [∀ g : Below H s i, CoreArithmeticNs172 H s (f g.val) j] :
    CoreArithmeticNs172 H s ((List.range x).map f).sum (max i j + 1) := core_arithmetic_prop_lem_8

theorem core_arithmetic_prop_lem_1400 (c : ℕ) (h : ∀ t, (∀ y j, j ≤ i → CoreArithmeticNs172 H s y j → CoreArithmeticNs172 H t y 0) → CoreArithmeticNs172 H t x c) :
    CoreArithmeticNs172 H s x (i + c) := ⟨fun g => by
  rw [add_comm, Function.iterate_add_apply]
  exact (h _ fun y j o a => ArtinGaloisStruct12 ((a.core_arithmetic_le_lem_78 o).le g)).le g⟩

variable [a : CoreArithmeticNs172 H s x i] [b : CoreArithmeticNs172 H s y j] [c : CoreArithmeticNs172 H s z k] [d : CoreArithmeticNs172 H s u l] [e : CoreArithmeticNs172 H s v m]
  [f : CoreArithmeticNs172 H s w n] {r q : ℕ}

variable (x)

include a in
theorem core_arithmetic_eq_lem_3856 (h : ∀ t [CoreArithmeticNs172 H t x 0], CoreArithmeticNs172 H t r q) : CoreArithmeticNs172 H s r (i + q) :=
  core_arithmetic_prop_lem_1400 q fun t o => @h t (o _ _ le_rfl a)

variable (y)

include a b in
theorem lift₂ (h : ∀ t [CoreArithmeticNs172 H t x 0] [CoreArithmeticNs172 H t y 0], CoreArithmeticNs172 H t r q) : CoreArithmeticNs172 H s r (max i j + q) :=
  core_arithmetic_prop_lem_1400 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b)

variable (z)

include a b c in
theorem lift₃ (h : ∀ t [CoreArithmeticNs172 H t x 0] [CoreArithmeticNs172 H t y 0] [CoreArithmeticNs172 H t z 0], CoreArithmeticNs172 H t r q) :
    CoreArithmeticNs172 H s r (max i (max j k) + q) :=
  core_arithmetic_prop_lem_1400 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c)

variable (u)

include a b c d in
theorem core_arithmetic_prop_lem_256 (h : ∀ t [CoreArithmeticNs172 H t x 0] [CoreArithmeticNs172 H t y 0] [CoreArithmeticNs172 H t z 0] [CoreArithmeticNs172 H t u 0], CoreArithmeticNs172 H t r q) :
    CoreArithmeticNs172 H s r (max i (max j (max k l)) + q) :=
  core_arithmetic_prop_lem_1400 q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d)

variable (v)

include a b c d e in
theorem core_arithmetic_prop_lem_824 (h : ∀ t [CoreArithmeticNs172 H t x 0] [CoreArithmeticNs172 H t y 0] [CoreArithmeticNs172 H t z 0] [CoreArithmeticNs172 H t u 0] [CoreArithmeticNs172 H t v 0], CoreArithmeticNs172 H t r q) :
    CoreArithmeticNs172 H s r (max i (max j (max k (max l m))) + q) := core_arithmetic_prop_lem_1400 q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)

variable (w)

include a b c d e f in
theorem core_arithmetic_prop_lem_1682 (h : ∀ t [CoreArithmeticNs172 H t x 0] [CoreArithmeticNs172 H t y 0] [CoreArithmeticNs172 H t z 0] [CoreArithmeticNs172 H t u 0] [CoreArithmeticNs172 H t v 0] [CoreArithmeticNs172 H t w 0],
    CoreArithmeticNs172 H t r q) : CoreArithmeticNs172 H s r (max i (max j (max k (max l (max m n)))) + q) := core_arithmetic_prop_lem_1400 q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)
    (o _ _ (by omega) f)

end CoreArithmeticNs172

theorem CoreArithmeticNs172.core_arithmetic_le_lem_3312 (g : CoreArithmeticNs3170 H) (h : CoreArithmeticNs172 H s x i) (o : CoreArithmeticNs172 H s i j) (p : j ≤ 99) : x ≤ jump H s :=
  (h.le g).trans (g.core_arithmetic_le_lem_2330 ((o.core_arithmetic_le_lem_78 p).le g) s)

theorem CoreArithmeticNs3170.core_arithmetic_le_lem_3312 (g : CoreArithmeticNs3170 H) (b : ℕ) : H b ≤ jump H b :=
  CoreArithmeticNs172.core_arithmetic_le_lem_3312 (i := 1) g ⟨fun _ => le_rfl⟩ inferInstance (by decide)

theorem CoreArithmeticNs3170.jump (g : CoreArithmeticNs3170 H) : CoreArithmeticNs3170 (jump H) :=
  ⟨fun _ _ o => (g.1.iterate _ o).trans (g.core_arithmetic_le_lem_2330 (g.1.iterate 99 o) _), fun b => (g.2 b).trans (g.core_arithmetic_le_lem_3312 b)⟩

theorem CoreArithmeticNs172.iterate {A : Type} {F : A → A} {P : ℕ → A → Prop} {a : A} (c : ℕ) (zero : P i a)
    (succ : ∀ j b, i ≤ j → P j b → P (j + c) (F b)) (n : ℕ) : P (i + n * c) (F^[n] a) := by
  induction n with
  | zero => simpa using zero
  | succ n o => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact succ _ _ le_self_add o

class CoreArithmeticNs64 (H : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  le : ∀ n d, C n d ≤ H (n + d)

instance (priority := 100) CoreArithmeticNs172.value_2 {C : ℕ → ℕ → ℕ} [h : CoreArithmeticNs64 H C] [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j] :
    CoreArithmeticNs172 H s (C x y) (max i j + 1 + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h.le x y).trans (g.1 ((CoreArithmeticNs172.add (x := x) (y := y)).le g))⟩

abbrev CoreArithmeticNs908 (H : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : Prop := CoreArithmeticNs64 H fun k => WittSubspaceNs1178.bound (e k)

instance {e : ℕ → ℕ} [h : CoreArithmeticNs908 H fun _ => e] [a : CoreArithmeticNs172 H s x i] : CoreArithmeticNs172 H s (WittSubspaceNs1178.bound e x) (i + 1) :=
  ⟨fun g => by
    rw [Function.iterate_succ_apply']
    exact (h.le 0 x).trans (g.1 ((zero_add x).trans_le (a.le g)))⟩

theorem core_arithmetic_mem_lem_52 (b k : ℕ) : ((IsWittSubspaceLePred60 b k).map List.length).sum = (2 * b + 1) ^ k * k := by
  have : (IsWittSubspaceLePred60 b k).length = (2 * b + 1) ^ k ∧ ∀ l ∈ IsWittSubspaceLePred60 b k, l.length = k := by
    unfold IsWittSubspaceLePred60
    induction k with
    | zero => simp
    | succ k o =>
      have e : (ArtinGaloisNs790.CoreArithmeticInjNs2.computable_eq_lem_550 b).length = 2 * b + 1 := by simp [ArtinGaloisNs790.CoreArithmeticInjNs2.computable_eq_lem_550]
      rw [Function.iterate_succ_apply']
      refine ⟨by simp [List.length_flatMap, e, o.1, pow_succ], ?_⟩
      simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨l, hl, x, -, rfl⟩
      simp [o.2 l hl]
  rw [List.sum_eq_length_nsmul _ k (List.forall_mem_map.2 this.2), List.length_map, this.1, smul_eq_mul]

theorem CoreArithmeticNs64.bound {e : ℕ → ℕ → ℕ} [CoreArithmeticNs64 H e] (g : CoreArithmeticNs3170 H) : CoreArithmeticNs908 (jump H) e :=
  ⟨fun k n => by
    have a : CoreArithmeticNs172 H (k + n) n 0 := .ArtinGaloisStruct12 le_add_self
    refine (CoreArithmeticNs172.iterate (P := fun j b => CoreArithmeticNs172 H (k + n) b j) 16 a (fun j b _ _ => ?_) (n + 1)).core_arithmetic_le_lem_3312 g
      inferInstance (by decide)
    have : CoreArithmeticNs172 H (k + n) k j := (CoreArithmeticNs172.ArtinGaloisStruct12 le_self_add).core_arithmetic_le_lem_78 j.zero_le
    exact max_self j ▸ CoreArithmeticNs172.lift₂ b k fun _ => by
      unfold WittSubspaceNs1178.matrix_linear_eq_lem_192
      exact .core_arithmetic_le_lem_78 inferInstance (by decide)⟩

end CoreArithmeticNs2522.Closed2
