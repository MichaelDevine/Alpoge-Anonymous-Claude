import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4729.N

def aux_sym_333 (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := F^[k]
variable {F G : ℕ → ℕ} {i j k R R' a b : ℕ} {x y : ℝ}
theorem aux_sym_7269 (b : ℕ) : 2 ^ 2 ^ (b + 5) ≤ ack 6 b := by
  have h : ∀ n, 2 ^ n ≤ ack 3 n := fun n => by rw [ack_three, pow_add]; have := Nat.one_le_two_pow (n := n); omega
  calc 2 ^ 2 ^ (b + 5) ≤ ack 3 (ack 3 (ack 4 b)) := (h _).trans (ack_mono_right 3 ((h _).trans (ack_mono_right 3 (by
        have := add_add_one_le_ack 4 b; omega))))
    _ = ack 4 (b + 1 + 1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
    _ ≤ _ := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem aux_sym_302 (b : ℕ) : (b + 3) ^ (b + 3) ≤ 2 ^ 2 ^ (b + 5) := by
  have h : (b + 3) * (b + 3) ≤ 2 ^ (b + 5) := by
    induction b with
    | zero => simp
    | succ b h => rw [show b + 1 + 5 = b + 5 + 1 from rfl, pow_succ]; nlinarith
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))
class Sc (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ b, 2 ^ 2 ^ (b + 5) ≤ F b
class aux_sym_8303 (F : ℕ → ℕ) : Prop where le : ∀ b, ack 6 b ≤ F b
variable [γ : Sc F]
omit γ in
theorem aux_eq_lem_9293 (k R : ℕ) : aux_sym_333 F (k + 1) R = F (aux_sym_333 F k R) := Function.iterate_succ_apply' _ _ _
omit γ in
theorem aux_eq_lem_5506 (j i R : ℕ) : aux_sym_333 F (i + j) R = aux_sym_333 F j (aux_sym_333 F i R) := by rw [add_comm]; exact Function.iterate_add_apply _ _ _ _
theorem aux_lem_29977 (k : ℕ) (h : R ≤ R') : aux_sym_333 F k R ≤ aux_sym_333 F k R' := γ.mono.iterate k h
theorem aux_le_lem_2368 (k R : ℕ) : R ≤ aux_sym_333 F k R := Function.id_le_iterate_of_id_le (fun n =>
  (le_self_add.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le).trans (γ.le n)) k R
class aux_sym_7326 (α : Type) where aux_sym_9945 : α → ℝ
instance : aux_sym_7326 ℕ := ⟨(↑)⟩
instance : aux_sym_7326 ℝ := ⟨abs⟩
instance : aux_sym_7326 ℤ := ⟨fun z => z.natAbs⟩
instance : aux_sym_7326 ℚ := ⟨fun q => (max q.num.natAbs q.den : ℕ)⟩
variable {α : Type} [aux_sym_7326 α] {c : α} {P Q : α → Prop}
class AuxStruct196 (G : semiOutParam (ℕ → ℕ)) (R : semiOutParam ℕ) (c : α) : Prop where le : aux_sym_7326.aux_sym_9945 c ≤ G R
class aux_sym_10005 (F : ℕ → ℕ) (k R : ℕ) (c : α) : Prop where le : aux_sym_7326.aux_sym_9945 c ≤ aux_sym_333 F k R
class aux_sym_5898 (j k : ℕ) (i : outParam ℕ) : Prop where eq : k = i + j
class AuxStruct77 (b : Bool) : Prop where eq : b = true
instance : AuxStruct77 (no_index true) := ⟨rfl⟩
class AuxStruct101 (R c : ℕ) : Prop where le : c ≤ R
inductive AuxNs1912 (G : ℕ → ℕ) (R : ℕ) (P : α → Prop) : Prop
  | intro (c : α) [n : AuxStruct196 G R c] (h : P c) : AuxNs1912 G R P
instance : aux_sym_5898 j (no_index (i + j)) i := ⟨rfl⟩
instance [h : AuxStruct101 b a] : AuxStruct101 (R + b) a := ⟨h.le.trans le_add_self⟩
instance [h : AuxStruct101 b a] : AuxStruct101 (b + R) a := ⟨h.le.trans le_self_add⟩
instance : AuxStruct101 a a := ⟨le_rfl⟩
theorem aux_sym_10005.aux_sym_121 (h : aux_sym_10005 F k R a) : a ≤ aux_sym_333 F k R := Nat.cast_le.1 h.le
theorem aux_sym_10005.aux_decl_157 (h : a ≤ aux_sym_333 F k R) : aux_sym_10005 F k R a := ⟨Nat.cast_le.2 h⟩
theorem aux_sym_10005.up (h : aux_sym_7326.aux_sym_9945 c ≤ ((aux_sym_333 F k R : ℝ) + 3) ^ (aux_sym_333 F k R + 3)) : aux_sym_10005 F (k + 1) R c := ⟨h.trans (by
  rw [aux_eq_lem_9293]; exact_mod_cast (aux_sym_302 _).trans (γ.le _))⟩
theorem aux_sym_10005.aux_sym_3485 (h : aux_sym_7326.aux_sym_9945 c ≤ ((aux_sym_333 F k R : ℝ) + 3) ^ 2) : aux_sym_10005 F (k + 1) R c :=
  .up (h.trans (pow_le_pow_right₀ (by linarith [(aux_sym_333 F k R).cast_nonneg (α := ℝ)]) (by omega)))
set_option synthInstance.checkSynthOrder false in
instance [AuxStruct77 (Nat.ble k k)] [h : aux_sym_10005 F k R c] : AuxStruct196 (aux_sym_333 F k) R c := ⟨h.le⟩
instance (priority := 9) aux_sym_10005.aux_sym_6150 [h : AuxStruct196 id R' c] [h' : aux_sym_10005 F k R R'] : aux_sym_10005 F k R c := ⟨h.le.trans h'.le⟩
instance (priority := 10) aux_sym_10005.aux_decl_256 [h : AuxStruct196 (aux_sym_333 F j) R' c] [e : aux_sym_5898 j k i] [h' : aux_sym_10005 F i R R'] : aux_sym_10005 F k R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [e.eq, aux_eq_lem_5506]; exact aux_lem_29977 j h'.aux_sym_121))⟩
instance (priority := 11) aux_sym_10005.aux_sym_9077 [h : AuxStruct196 F R' c] [h' : aux_sym_10005 F k R R'] : aux_sym_10005 F (k + 1) R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [aux_eq_lem_9293]; exact γ.mono h'.aux_sym_121))⟩
instance (priority := 20) [h : AuxStruct101 R a] : aux_sym_10005 F k R a := .aux_decl_157 (h.le.trans (aux_le_lem_2368 k R))
instance (priority := high) [e : AuxStruct77 (Nat.ble a 4000000000)] : aux_sym_10005 F (k + 1) R a := .aux_decl_157 (by
  have : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ (aux_sym_333 F k R + 5) := by gcongr; omega
  rw [aux_eq_lem_9293]; exact le_trans (le_trans (show a ≤ _ by have := Nat.le_of_ble_eq_true e.eq; omega) this) (γ.le _))
section
variable [h : aux_sym_10005 F k R x] [h' : aux_sym_10005 F k R y] [u : aux_sym_10005 F k R a] [v : aux_sym_10005 F k R b]
instance aux_sym_10005.add : aux_sym_10005 F (k + 1) R (x + y) := .aux_sym_3485 ((abs_add_le _ _).trans (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; nlinarith [(aux_sym_333 F k R).cast_nonneg (α := ℝ)]))
instance aux_sym_10005.mul : aux_sym_10005 F (k + 1) R (x * y) := .aux_sym_3485 ((abs_mul _ _).trans_le (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; rw [sq]; gcongr <;> linarith))
instance aux_sym_10005.pow : aux_sym_10005 F (k + 1) R (x ^ a) := .up ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h.le.trans (le_add_of_nonneg_right
  zero_le_three)) _).trans (pow_le_pow_right₀ (by linarith [(aux_sym_333 F k R).cast_nonneg (α := ℝ)]) (u.aux_sym_121.trans le_self_add))))
instance aux_sym_10005.aux_decl_221 : aux_sym_10005 F k R (a : ℝ) := ⟨(Nat.abs_cast a).trans_le u.le⟩
omit u in
theorem aux_sym_10005.aux_decl_679 (u : aux_sym_10005 F k R (a : ℝ)) : aux_sym_10005 F k R a := ⟨(Nat.abs_cast a).ge.trans u.le⟩
instance : aux_sym_10005 F k R (-x) := ⟨(abs_neg x).trans_le h.le⟩
instance : aux_sym_10005 F k R |x| := ⟨(abs_abs x).trans_le h.le⟩
instance : aux_sym_10005 F (k + 1) R (x - y) := sub_eq_add_neg x y ▸ inferInstance
instance : aux_sym_10005 F k R (max x y) := max_rec' (aux_sym_10005 F k R) h h'
instance : aux_sym_10005 F k R ⌈x⌉₊ := .aux_decl_157 (Nat.ceil_le.2 ((le_abs_self x).trans h.le))
instance : aux_sym_10005 F k R ⌊x⌋₊ := .aux_decl_157 ((Nat.floor_le_ceil x).trans (aux_sym_10005.aux_sym_121 inferInstance))
instance : aux_sym_10005 F (k + 1) R (Real.exp x) := .up ((abs_of_pos (Real.exp_pos x)).trans_le ((Real.exp_le_exp.2 ((le_abs_self x).trans
  (h.le.trans (Nat.cast_le.2 le_self_add)))).trans ((Real.exp_one_pow _).ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [(aux_sym_333 F k R).cast_nonneg (α := ℝ), Real.exp_one_lt_three]) _))))
instance : aux_sym_10005 F (k + 1) R (a + b) := .aux_decl_679 (Nat.cast_add (R := ℝ) a b ▸ inferInstance)
instance : aux_sym_10005 F (k + 1) R (a * b) := .aux_decl_679 (Nat.cast_mul (α := ℝ) a b ▸ inferInstance)
instance : aux_sym_10005 F (k + 1) R (a ^ b) := .aux_decl_679 (Nat.cast_pow (α := ℝ) a b ▸ inferInstance)
instance : aux_sym_10005 F (k + 1) R a.succ := .aux_sym_3485 ((Nat.cast_succ a).trans_le (by have : (a : ℝ) ≤ _ := u.le; nlinarith [(aux_sym_333 F k R).cast_nonneg (α := ℝ)]))
instance : aux_sym_10005 F (k + 1) R a.factorial := .aux_decl_157 (a.factorial_le_pow.trans (aux_sym_10005.aux_sym_121 inferInstance))
instance : aux_sym_10005 F (k + 1) R (a.choose b) := .aux_decl_157 ((Nat.choose_le_pow a b).trans (aux_sym_10005.aux_sym_121 inferInstance))
instance : aux_sym_10005 F k R (max a b) := max_rec' (aux_sym_10005 F k R) u v
omit v
instance : aux_sym_10005 F k R (a - b) := .aux_decl_157 ((Nat.sub_le a b).trans u.aux_sym_121)
instance : aux_sym_10005 F k R (a / b) := .aux_decl_157 ((Nat.div_le_self a b).trans u.aux_sym_121)
end
instance [a.AtLeastTwo] [u : aux_sym_10005 F k R (OfNat.ofNat a : ℕ)] : aux_sym_10005 F k R (no_index (OfNat.ofNat a : ℝ)) := aux_sym_10005.aux_decl_221 (u := u)
instance : aux_sym_10005 F k R (0 : ℝ) := ⟨abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance : aux_sym_10005 F (k + 1) R (1 : ℝ) := Nat.cast_one (R := ℝ) ▸ inferInstance
instance : aux_sym_10005 F (k + 1) R Real.pi := ⟨(abs_of_pos Real.pi_pos).trans_le (Real.pi_le_four.trans (by
  exact_mod_cast (inferInstance : aux_sym_10005 F (k + 1) R 4).aux_sym_121))⟩
section
variable {z : ℤ} {q : ℚ}
instance [h : aux_sym_10005 F k R x] [aux_sym_10005 F k R y⁻¹] : aux_sym_10005 F (k + 1) R (x / y) := (div_eq_mul_inv x y).symm ▸ inferInstance
instance [h : aux_sym_10005 F k R x] : aux_sym_10005 F k R x⁻¹⁻¹ := (inv_inv x).symm ▸ h
instance [aux_sym_10005 F k R x⁻¹] [aux_sym_10005 F k R y⁻¹] : aux_sym_10005 F (k + 1) R (x * y)⁻¹ := (mul_inv x y).symm ▸ inferInstance
instance [aux_sym_10005 F k R x⁻¹] [aux_sym_10005 F k R y] : aux_sym_10005 F (k + 1) R (x / y)⁻¹ := (inv_div x y).symm ▸ inferInstance
instance [aux_sym_10005 F k R x⁻¹] [aux_sym_10005 F k R a] : aux_sym_10005 F (k + 1) R (x ^ a)⁻¹ := inv_pow x a ▸ inferInstance
instance [h : aux_sym_10005 F k R x⁻¹] [h' : aux_sym_10005 F k R y⁻¹] : aux_sym_10005 F k R (min x y)⁻¹ := min_rec' (fun x : ℝ => aux_sym_10005 F k R x⁻¹) h h'
instance [h : aux_sym_10005 F k R x] [h' : aux_sym_10005 F k R y] : aux_sym_10005 F k R (min x y) := min_rec' (aux_sym_10005 F k R) h h'
instance [aux_sym_10005 F k R x] : aux_sym_10005 F (k + 1) R (Real.exp x)⁻¹ := Real.exp_neg x ▸ inferInstance
theorem aux_sym_10005.aux_lem_262 [h : aux_sym_10005 F k R y] (l : |x| ≤ y) : aux_sym_10005 F k R x := ⟨l.trans ((le_abs_self y).trans h.le)⟩
theorem aux_sym_10005.aux_lem_208 [h : aux_sym_10005 F k R b] (l : a ≤ b) : aux_sym_10005 F k R a := .aux_decl_157 (l.trans h.aux_sym_121)
theorem aux_sym_10005.aux_decl_130 (l : 1 ≤ x) : aux_sym_10005 F (k + 1) R x⁻¹ := .aux_lem_262 (y := 1) ((abs_of_nonneg (by positivity)).trans_le (inv_le_one_of_one_le₀ l))
instance aux_sym_10005.h_step_22259 : aux_sym_10005 F (k + 1) R (a : ℝ)⁻¹ := .aux_lem_262 (y := 1) ((abs_of_nonneg (by positivity)).trans_le a.cast_inv_le_one)
instance [a.AtLeastTwo] : aux_sym_10005 F (k + 1) R (no_index (OfNat.ofNat a : ℝ))⁻¹ := aux_sym_10005.h_step_22259
instance : aux_sym_10005 F (k + 1) R (1 : ℝ)⁻¹ := .aux_decl_130 le_rfl
instance : aux_sym_10005 F (k + 1) R Real.pi⁻¹ := .aux_decl_130 (one_le_two.trans Real.two_le_pi)
instance [aux_sym_10005 F k R x] : aux_sym_10005 F (k + 1) R √x := .aux_lem_262 (y := Real.exp x) ((abs_of_nonneg x.sqrt_nonneg).trans_le
  (Real.sqrt_le_iff.2 ⟨(Real.exp_pos x).le, by rw [← Real.exp_nat_mul]; nlinarith [Real.add_one_le_exp ((2 : ℕ) * x), Real.exp_pos ((2 : ℕ) * x),
    show ((2 : ℕ) : ℝ) = 2 from rfl]⟩))
instance [aux_sym_10005 F k R a] : aux_sym_10005 F k R (Real.log a) := .aux_lem_262 (y := a) ((abs_of_nonneg (Real.log_natCast_nonneg a)).trans_le
  (Real.log_le_self a.cast_nonneg))
instance [h : aux_sym_10005 F k R z] : aux_sym_10005 F k R z.natAbs := ⟨h.le⟩
instance [h : aux_sym_10005 F k R z] : aux_sym_10005 F k R (z : ℝ) := ⟨(Int.cast_abs.symm.trans (Nat.cast_natAbs z).symm).trans_le h.le⟩
instance [h : aux_sym_10005 F k R a] : aux_sym_10005 F k R (a : ℤ) := ⟨h.le⟩
instance [h : aux_sym_10005 F k R q] : aux_sym_10005 F k R q.den := ⟨(Nat.cast_le.2 (le_max_right _ _)).trans h.le⟩
instance [h : aux_sym_10005 F k R q] : aux_sym_10005 F k R q.num := ⟨(Nat.cast_le.2 (le_max_left _ _)).trans h.le⟩
instance [aux_sym_10005 F (k + 1) R q] : aux_sym_10005 F (k + 2) R (q : ℝ) := (Rat.cast_def (K := ℝ) q).symm ▸ inferInstance
instance [aux_sym_10005 F k R a] (t : Fin a) : aux_sym_10005 F k R t.1 := .aux_lem_208 t.2.le
instance [h : aux_sym_10005 F k R a] : aux_sym_10005 F k R (Fintype.card (Fin a)) := (Fintype.card_fin a).symm ▸ h
instance [s : aux_sym_8303 F] [h : aux_sym_10005 F k R a] [e : AuxStruct77 (Nat.ble b 6)] : aux_sym_10005 F (k + 1) R (ack b a) := .aux_decl_157 (by
  rw [aux_eq_lem_9293]; exact (ack_le_ack (Nat.le_of_ble_eq_true e.eq) h.aux_sym_121).trans (s.le _))
instance (priority := 15) [h : aux_sym_10005 F k R a] : aux_sym_10005 F (k + 1) R (no_index (F a)) := .aux_decl_157 (by rw [aux_eq_lem_9293]; exact γ.mono h.aux_sym_121)
theorem aux_sym_10005.aux_decl_213 {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ t ∈ s, aux_sym_10005 F k R (f t)) : aux_sym_10005 F k R (s.sup f) :=
  .aux_decl_157 (Finset.sup_le fun t m => (h t m).aux_sym_121)
theorem aux_sym_10005.aux_sym_39 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [aux_sym_10005 F k R s.card] (h : ∀ t ∈ s, aux_sym_10005 F k R (f t)) : aux_sym_10005 F (k + 1) R (∑ t ∈ s, f t) :=
  have := aux_sym_10005.aux_decl_213 s h; .aux_lem_208 (b := s.card * s.sup f) (Finset.sum_le_card_nsmul s f _ fun _ => Finset.le_sup)
theorem aux_sym_10005.aux_decl_100 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [aux_sym_10005 F k R s.card] (h : ∀ t ∈ s, aux_sym_10005 F k R (f t)) : aux_sym_10005 F (k + 1) R (∏ t ∈ s, f t) :=
  have := aux_sym_10005.aux_decl_213 s h; .aux_lem_208 (Finset.prod_le_pow_card s f _ fun _ => Finset.le_sup)
theorem aux_sym_10005.aux_sym_225 (h : aux_sym_10005 F k R c) : AuxStruct196 (aux_sym_333 F k) R c := ⟨h.le⟩
theorem aux_sym_2349 (a : ℕ) [h : aux_sym_10005 F k R a] : a ≤ F^[k] R := h.aux_sym_121
theorem aux_le_lem_2482 (x : ℝ) [h : aux_sym_10005 F k R x] : |x| ≤ (F^[k] R : ℕ) := h.le
instance : Sc (ack 6) := ⟨ack_mono_right 6, aux_sym_7269⟩
instance : aux_sym_8303 (ack 6) := ⟨fun _ => le_rfl⟩
instance : Sc (aux_sym_333 F (k + 1)) := ⟨γ.mono.iterate _, fun R => (γ.le R).trans (aux_le_lem_2368 k _)⟩
end
omit γ
theorem aux_lem_18451 (h : a ≤ G R) : AuxStruct196 G R a := ⟨Nat.cast_le.2 h⟩
theorem aux_lem_1167 (h : a ≤ R) : AuxStruct196 id R a := aux_lem_18451 h
theorem AuxNs1912.elim {q : Prop} (h : AuxNs1912 G R P) (f : ∀ c, P c → ∀ [AuxStruct196 G R c], q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem AuxNs1912.iff {P : ℕ → Prop} : AuxNs1912 G R P ↔ ∃ c ≤ G R, P c :=
  ⟨(·.elim fun c h => ⟨c, Nat.cast_le.1 (AuxStruct196.le (c := c)), h⟩), fun ⟨c, l, h⟩ => have := aux_lem_18451 l; ⟨c, h⟩⟩
theorem AuxNs1912.ex (h : AuxNs1912 G R P) : ∃ c, P c := h.elim fun c h => ⟨c, h⟩
def aux_sym_1633 (G : ℕ → ℕ) (R : ℕ) : ℕ := G R
instance : AuxStruct196 G R (aux_sym_1633 G R) := ⟨le_rfl⟩
theorem AuxNs1912.aux_lem_508 {G' : ℕ → ℕ} (f : ∀ c, P c → ∀ [AuxStruct196 G' R' c], Q c) (h : AuxNs1912 G' R' P) [u : AuxStruct196 G R (aux_sym_1633 G' R')] : AuxNs1912 G R Q :=
  h.elim fun c h => have q := f c h; have : AuxStruct196 G R c := ⟨(AuxStruct196.le (G := G') (R := R')).trans u.le⟩; ⟨c, q⟩
inductive AuxInd4 (G : ℕ → ℕ) (R : ℕ) (P : ℝ → Prop) : Prop
  | intro (c : ℝ) [n : AuxStruct196 G R c⁻¹] (h : P c) : AuxInd4 G R P
theorem AuxNs1912.aux_sym_78 {ι : Sort*} {r : ι → ℕ} {P : ι → α → Prop} (h : ∀ e, AuxNs1912 G (r e) (P e)) :
    ∃ c : ι → α, (∀ e, AuxStruct196 G (r e) (c e)) ∧ ∀ e, P e (c e) := by
  have : ∀ e, ∃ c, AuxStruct196 G (r e) c ∧ P e c := fun e => (h e).elim fun c h => ⟨c, inferInstance, h⟩
  choose c a b using this
  exact ⟨c, a, b⟩

def aux_sym_9184 (F : ℕ → ℕ) (k R : ℕ) (P : ℕ → Prop) : Prop := ∀ c, aux_sym_333 F k R ≤ c → P c
theorem aux_sym_9184.aux_decl_400 {P Q : ℕ → Prop} (h : aux_sym_9184 F k R P) (h' : aux_sym_9184 F k R Q) : aux_sym_9184 F k R fun c => P c ∧ Q c := fun c l => ⟨h c l, h' c l⟩
theorem aux_sym_9184.mono {P Q : ℕ → Prop} (h : aux_sym_9184 F k R P) (f : ∀ c, P c → Q c) : aux_sym_9184 F k R Q := fun c l => f c (h c l)
theorem aux_sym_9184.exists {P : ℕ → Prop} (h : aux_sym_9184 F k R P) : AuxNs1912 (aux_sym_333 F k) R P := AuxNs1912.iff.2 ⟨_, le_rfl, h _ le_rfl⟩
include γ
theorem aux_lem_13779 (a : ℕ) [u : aux_sym_10005 F k R a] : aux_sym_9184 F k R (a ≤ ·) := fun _ => u.aux_sym_121.trans
theorem aux_sym_4795 {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ e [AuxStruct196 id n e], aux_sym_9184 F k R (P e)) : AuxNs1912 (aux_sym_333 F k) R fun c => ∀ e ≤ n, P e c :=
  AuxNs1912.iff.2 ⟨_, le_rfl, fun e l => have := aux_lem_1167 l; h e _ le_rfl⟩
def aux_sym_360 (F : ℕ → ℕ) (k R : ℕ) (f : ℝ → ℝ) : Prop := aux_sym_9184 F k R fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
section
variable {f g : ℝ → ℝ}
theorem aux_sym_360.aux_decl_157 (c : ℕ) [u : aux_sym_10005 F k R c] (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : aux_sym_360 F k R f :=
  fun _ l x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) (u.aux_sym_121.trans l))
instance : aux_sym_10005 F k R (aux_sym_333 F k R) := .aux_decl_157 le_rfl
theorem aux_sym_360.aux_decl_6 : aux_sym_360 F (k + 1) R fun x => x := .aux_decl_157 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem aux_sym_360.const (a : ℝ) [aux_sym_10005 F k R a] : aux_sym_360 F k R fun _ => a := .aux_decl_157 ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem aux_sym_360.add (hf : aux_sym_360 F k R f) (hg : aux_sym_360 F k R g) : aux_sym_360 F (k + 1) R fun x => f x + g x := .aux_decl_157 (aux_sym_333 F k R).succ fun x hx => (abs_add_le _ _).trans (by
  rw [pow_succ]
  nlinarith [hf _ le_rfl x hx, hg _ le_rfl x hx, mul_nonneg hx ((abs_nonneg _).trans (hf _ le_rfl x hx))])
theorem aux_sym_360.mul (hf : aux_sym_360 F k R f) (hg : aux_sym_360 F k R g) : aux_sym_360 F (k + 1) R fun x => f x * g x := .aux_decl_157 (aux_sym_333 F k R + aux_sym_333 F k R) fun x hx => by
  rw [abs_mul, pow_add]
  exact mul_le_mul (hf _ le_rfl x hx) (hg _ le_rfl x hx) (abs_nonneg _) (by positivity)
theorem aux_sym_360.pow {n : ℕ} [aux_sym_10005 F k R n] (hf : aux_sym_360 F k R f) : aux_sym_360 F (k + 1) R fun x => f x ^ n := .aux_decl_157 (aux_sym_333 F k R * n) fun x hx => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ le_rfl x hx) n
end
omit γ
def aux_sym_5800 (t : ℕ) (f : ℕ → ℕ) : Prop := AuxNs1912 id t fun c : ℕ => ∀ X, 2 ≤ X → f X ≤ X ^ c
section
variable {f g : ℕ → ℕ} {s t : ℕ}
theorem aux_sym_5800.aux_decl_157 (h : ∀ X, 2 ≤ X → f X ≤ X ^ t) : aux_sym_5800 t f := AuxNs1912.iff.2 ⟨t, le_rfl, h⟩
theorem aux_sym_5800.le (h : aux_sym_5800 t f) (X : ℕ) (l : 2 ≤ X) : f X ≤ X ^ t :=
  let ⟨_, u, v⟩ := AuxNs1912.iff.1 h; (v X l).trans (Nat.pow_le_pow_right (by omega) u)
theorem aux_sym_5800.const (n : ℕ) : aux_sym_5800 n fun _ => n := .aux_decl_157 fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem aux_sym_5800.aux_decl_6 : aux_sym_5800 1 fun X => X := .aux_decl_157 fun _ _ => (pow_one _).ge
theorem aux_sym_5800.mul (h : aux_sym_5800 s f) (h' : aux_sym_5800 t g) : aux_sym_5800 (s + t) fun X => f X * g X :=
  .aux_decl_157 fun X l => pow_add X s t ▸ Nat.mul_le_mul (h.le X l) (h'.le X l)
theorem aux_sym_5800.add (h : aux_sym_5800 s f) (h' : aux_sym_5800 t g) : aux_sym_5800 (s + t + 1) fun X => f X + g X := .aux_decl_157 fun X l => by
  have a := (h.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right s t))
  have b := (h'.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left t s))
  rw [pow_succ]; nlinarith
theorem aux_sym_5800.pow (h : aux_sym_5800 s f) (n : ℕ) : aux_sym_5800 (s * n) fun X => f X ^ n := .aux_decl_157 fun X l => pow_mul X s n ▸ Nat.pow_le_pow_left (h.le X l) n
theorem aux_sym_5800.mono (h : aux_sym_5800 s f) (u : ∀ X, 2 ≤ X → g X ≤ f X) : aux_sym_5800 s g := .aux_decl_157 fun X l => (u X l).trans (h.le X l)
end

end aux_sym_4729.N
