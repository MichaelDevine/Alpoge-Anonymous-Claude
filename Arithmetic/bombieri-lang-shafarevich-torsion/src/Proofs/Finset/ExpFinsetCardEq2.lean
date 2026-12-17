import Proofs.NumberField.NumberFieldMvpolyMatrix45

set_option autoImplicit false
namespace aux_sym_3620

theorem aux_eq_lem_5002 (k x : ℕ) : aux_sym_8248 k x = AuxNs6402.aux_sym_8248 k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [aux_sym_8248, AuxNs6402.aux_sym_8248, ih]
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
theorem aux_eq_lem_13095 (k R : ℕ) : E (k + 1) R = aux_sym_8248 (E k R) (E k R) := rfl
theorem aux_eq_lem_6207 (R : ℕ) : E 0 R = R := rfl
theorem aux_eq_lem_9873 (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [aux_eq_lem_13095, ih, Nat.add_right_comm, aux_eq_lem_13095]
theorem aux_le_lem_9176 {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => aux_le_lem_8309 _ _) h
theorem aux_le_lem_6896 (k R : ℕ) : R ≤ E k R := aux_le_lem_9176 (Nat.zero_le k) R
theorem aux_le_lem_7464 (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (aux_le_lem_2757 ih _).trans (aux_lem_19385 _ ih)
theorem aux_sym_6058.mono {R R' : ℕ} (h : aux_sym_6058 R) (h' : R ≤ R') : aux_sym_6058 R' := le_trans h h'
theorem aux_sym_6058.E {R : ℕ} (h : aux_sym_6058 R) (k : ℕ) : aux_sym_6058 (E k R) := h.mono (aux_le_lem_6896 k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (aux_le_lem_9176 hjk R)
theorem aux_sym_8093 {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (aux_le_lem_6896 k R)
theorem aux_le_lem_10282 {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (aux_le_lem_9176 hjk R))
theorem aux_le_lem_179 {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (aux_le_lem_6896 k R))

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
theorem aux_sym_302 {k R a : ℕ} (hR : aux_sym_6058 R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (aux_le_lem_2757 (le_trans (by norm_num) (hR.E k)) _)
theorem aux_sym_10407 {R a : ℕ} (hR : aux_sym_6058 R) (h : Le 99 R a) : a ≤ E 1 R := aux_sym_302 (k := 0) hR h
theorem aux_decl_214 {R n : ℕ} (hR : aux_sym_6058 R) (hn : n ≤ R) : aux_sym_8248 (99 * n) R ≤ E 2 R :=
  (aux_le_lem_2757 (aux_sym_10407 hR ((Le.mul Le.aux_sym_373 (Le.aux_decl_256 hn) : Le 1 R _).mono)) R).trans (aux_lem_19385 _ (aux_le_lem_6896 1 R))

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
theorem aux_decl_526 {k R : ℕ} {x : ℝ} (hR : aux_sym_6058 R) (h : AuxNs1116 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (aux_sym_302 hR h2))

example {R a b : ℕ} (hR : aux_sym_6058 R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := aux_sym_8093 4 ha
  have hb : b ≤ E 4 R := up hb
  refine aux_sym_302 hR ?_
  repeat' first | exact Le.aux_decl_256 ha | exact Le.aux_decl_256 hb | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357

theorem aux_sym_8606.aux_sym_7269 {g M b : ℕ} (h : aux_sym_8606 g M b) : aux_sym_6058 b :=
  le_trans (le_trans (show 65536 ≤ aux_sym_8248 2 4 from le_rfl) ((aux_lem_19385 2 (by omega)).trans (aux_le_lem_2757 (by norm_num) _)))
    (h.low.trans h.le.1)
theorem aux_sym_8606.aux_sym_1786 {g M b : ℕ} (h : aux_sym_8606 g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((aux_le_lem_8309 3 _).trans (h.low.trans h.le.1))
theorem aux_sym_8606.aux_sym_233 {g M b : ℕ} (h : aux_sym_8606 g M b) : 0 < M := h.aux_sym_5190.1

end aux_sym_3620
