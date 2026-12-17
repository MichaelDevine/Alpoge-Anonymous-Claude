import Proofs.NumberField.NumberFieldMvpolyFinrank5
set_option autoImplicit false

namespace AuxNs3482
def aux_sym_6058 (R : ℕ) : Prop := 65536 ≤ R
theorem aux_eq_lem_13993 (k x : ℕ) : aux_sym_8248 (k + 1) x = 2 ^ aux_sym_8248 k x := rfl
theorem aux_eq_lem_8616 (a b x : ℕ) : aux_sym_8248 a (aux_sym_8248 b x) = aux_sym_8248 (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [aux_eq_lem_13993, ih, Nat.add_right_comm, aux_eq_lem_13993]
theorem aux_le_lem_2757 {a b : ℕ} (h : a ≤ b) (x : ℕ) : aux_sym_8248 a x ≤ aux_sym_8248 b x :=
  monotone_nat_of_le_succ (f := fun k => aux_sym_8248 k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem aux_le_lem_8309 (k x : ℕ) : x ≤ aux_sym_8248 k x := aux_le_lem_2757 (Nat.zero_le k) x
theorem aux_lem_19385 (k : ℕ) {x y : ℕ} (h : x ≤ y) : aux_sym_8248 k x ≤ aux_sym_8248 k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem aux_sym_6058.mono {R aux_sym_7689 : ℕ} (h : aux_sym_6058 R) (h2 : R ≤ aux_sym_7689) : aux_sym_6058 aux_sym_7689 := le_trans h h2
def Le (j R a : ℕ) : Prop := aux_sym_6058 R → a ≤ aux_sym_8248 j R
theorem aux_le_lem_4 {x : ℕ} (h : aux_sym_6058 x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem aux_sym_6058.aux_sym_8248 {R : ℕ} (h : aux_sym_6058 R) (j : ℕ) : aux_sym_6058 (aux_sym_8248 j R) := h.mono (aux_le_lem_8309 j R)
namespace Le
variable {j R a b : ℕ}
theorem aux_decl_256 (h : a ≤ R) : Le j R a := fun _ => h.trans (aux_le_lem_8309 j R)
theorem aux_sym_373 (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (aux_le_lem_8309 j R)
theorem aux_lem_283 (h : a ≤ 65536) : Le j R a := aux_sym_373 h
theorem aux_sym_224 (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (aux_le_lem_2757 hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (aux_le_lem_4 (hR.aux_sym_8248 j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := aux_le_lem_4 (hR.aux_sym_8248 j); have h4 : 65536 ≤ aux_sym_8248 j R := hR.aux_sym_8248 j
  rw [aux_eq_lem_13993]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ aux_sym_8248 j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (aux_sym_8248 j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ aux_sym_8248 (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (aux_le_lem_4 (hR.aux_sym_8248 j)))
theorem aux_lem_357 (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).aux_sym_224 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem aux_sym_60 (ha : Le j R a) : Le j R (a - b) := ha.aux_sym_224 (Nat.sub_le _ _)
theorem aux_sym_39 {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (aux_le_lem_4 (hR.aux_sym_8248 j)))
end Le
def AuxNs1116 (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace AuxNs1116
variable {j R b : ℕ} {x y : ℝ}
theorem aux_decl_256 (h0 : 0 ≤ x) (h : x ≤ R) : AuxNs1116 j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.aux_decl_256 le_rfl⟩
theorem aux_sym_373 (h : |x| ≤ 65536 := by norm_num) : AuxNs1116 j R x := ⟨65536, by exact_mod_cast h, Le.aux_sym_373⟩
theorem aux_decl_221 (h : Le j R b) : AuxNs1116 j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem aux_sym_224 (h : |x| ≤ |y|) (hy : AuxNs1116 j R y) : AuxNs1116 j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : AuxNs1116 j R x) (hjk : j ≤ k := by norm_num) : AuxNs1116 k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : AuxNs1116 j R x) (hy : AuxNs1116 j R y) : AuxNs1116 (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : AuxNs1116 j R x) (hy : AuxNs1116 j R y) : AuxNs1116 (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : AuxNs1116 j R x) (hb : Le j R b) : AuxNs1116 (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : AuxNs1116 j R x) (hy : AuxNs1116 j R y) : AuxNs1116 j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem aux_lem_90 (hx : AuxNs1116 j R x) : AuxNs1116 j R |x| := hx.aux_sym_224 (abs_abs x).le
theorem exp (hx : AuxNs1116 j R x) : AuxNs1116 (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.aux_sym_373 h2⟩
theorem aux_sym_145 (hx : AuxNs1116 j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.aux_sym_224 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end AuxNs1116

def T (k x : ℕ) : ℕ := aux_sym_8248 k (x + 65536)
theorem aux_lem_30024 (k x : ℕ) : aux_sym_6058 (T k x) := (Nat.le_add_left _ _).trans (aux_le_lem_8309 k _)
theorem aux_le_lem_4708 (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (aux_le_lem_8309 k _)
theorem aux_le_lem_5015 {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (aux_le_lem_2757 h _).trans (aux_lem_19385 _ (Nat.add_le_add_right h' _))
theorem aux_decl_548 {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (aux_le_lem_5015 hjk hxy)
theorem aux_sym_8093 {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (aux_le_lem_4708 k x)
theorem aux_decl_769 {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  aux_decl_548 ((h (aux_lem_30024 k x)).trans_eq (aux_eq_lem_8616 j k _)) hn le_rfl
theorem aux_decl_526 {a : ℝ} {n x : ℕ} (j k : ℕ) (h : AuxNs1116 j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self a).trans h1).trans (Nat.cast_le.2 (aux_decl_769 j k h2 hn))
theorem Le.T {j R a : ℕ} (k : ℕ) (h : Le j R a) : Le (k + (j + 1)) R (T k a) := fun hR =>
  (aux_lem_19385 k ((h.add Le.aux_sym_373) hR)).trans_eq (aux_eq_lem_8616 _ _ _)
theorem aux_le_lem_10082 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x := aux_decl_769 (j + (0 + 1)) k ((Le.aux_decl_256 h).T j)
theorem aux_le_lem_6461 (j n x : ℕ) : (T j)^[n] x ≤ T ((j + 1) * n) x := by
  induction n with
  | zero => exact aux_le_lem_4708 _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact aux_decl_548 (aux_le_lem_10082 ih) (le_of_eq (by ring))
theorem aux_le_lem_7736 (k x : ℕ) : x + k ≤ aux_sym_8248 k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)
theorem aux_le_lem_8094 (k x : ℕ) : T k x ≤ aux_sym_8248 (k + x + 4) 1 := by
  rw [← aux_eq_lem_8616, ← aux_eq_lem_8616, T, add_comm]
  exact aux_lem_19385 _ (aux_le_lem_7736 x _)

example {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ T 3 x) : (a + 2) ^ b * b.factorial + 7 ≤ T 20 x := by
  have ha := aux_sym_8093 3 ha
  refine aux_decl_769 9 3 ?_
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357

end AuxNs3482
