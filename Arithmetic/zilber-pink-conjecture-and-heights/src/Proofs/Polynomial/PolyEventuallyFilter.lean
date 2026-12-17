import Proofs.Matrix.MatrixExpFinset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4729.aux_sym_10314
open Filter
def auxDef_4254 (P : ℕ → Prop) : AuxStruct232 := ⟨fun R => ∀ c ≥ R, P c, fun h l c m => h c (l.trans m)⟩
def aux_sym_123 {α : Type} (b f : α → ℝ) : AuxStruct232 := ⟨fun R => ∀ x, 2 ≤ b x → |f x| ≤ b x ^ R, fun h l x m =>
  (h x m).trans (pow_le_pow_right₀ (one_le_two.trans m) l)⟩
def aux_sym_6544 (X : ℕ) : ℝ := X + 2
def aux_sym_4373 {α : Type} (b : α → ℝ) (f : α → ℕ) : AuxStruct232 := aux_sym_123 b fun x => f x
variable [Sc] {S : AuxStruct232} {i j n : ℕ} {P Q : ℕ → Prop} {α : Type} {b f g : α → ℝ} {u v : α → ℕ}
theorem aux_lem_15457 (h : ∀ᶠ c in atTop, P c) : aux_sym_2678 (auxDef_4254 P) 0 aux_sym_10453 P := .aux_decl_157 h.exists fun R s => ⟨R, le_refl R, s R le_rfl⟩
theorem aux_lem_13779 (h : ∀ᶠ c in atTop, P c) : aux_sym_2678 (auxDef_4254 P) 0 aux_sym_10453 fun a => ∀ c ≥ a, P c := .aux_decl_157 (eventually_atTop.1 h) fun R s => ⟨R, le_refl R, s⟩
theorem aux_sym_4795 {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : aux_sym_2678 (auxDef_4254 fun c => ∀ e ≤ n, P e c) 0 aux_sym_10453 fun c => ∀ e ≤ n, P e c :=
  aux_lem_15457 ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e)
theorem aux_lem_7949 (h : ∃ c, P c) : aux_sym_2678 (auxDef_4254 P) 0 aux_sym_10453 P := .aux_decl_157 h fun R s => ⟨R, le_refl R, s R le_rfl⟩
namespace aux_sym_5701
instance h_step_33872 [aux_sym_5701 S (auxDef_4254 P) i] [aux_sym_5701 S (auxDef_4254 Q) j] : aux_sym_5701 S (auxDef_4254 fun c => P c ∧ Q c) (Nat.add i j) :=
  aux_sym_9211 (T := (auxDef_4254 P).aux_decl_400 (auxDef_4254 Q)) fun _ h c m => ⟨h.1 c m, h.2 c m⟩
instance h_step_8184 [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (auxDef_4254 fun c => n ≤ c) i := aux_sym_9211 (T := aux_sym_10453 n) fun _ h _ m => le_trans h m
instance h_step_362 [aux_sym_5701 S (aux_sym_10453 n.succ) i] : aux_sym_5701 S (auxDef_4254 fun c => n < c) i := h_step_8184
instance h_step_17564 {P : ℕ → ℕ → Prop} [x : aux_sym_5701 S (aux_sym_10453 n) i] [y : ∀ e, aux_sym_5701 (S.aux_decl_400 (aux_sym_10453 e)) (auxDef_4254 (P e)) j] :
    aux_sym_5701 S (auxDef_4254 fun c => ∀ e ≤ n, P e c) (Nat.add j i) := ⟨fun R h c m e l =>
  (y e).le _ ⟨S.mono h (aux_le_lem_2368 i R), le_trans l (x.le R h)⟩ c ((aux_eq_lem_5506 j i R).ge.trans m)⟩
instance h_step_18466 {f : ℝ → ℝ} [aux_sym_5701 S (aux_sym_123 (· + 2) f) i] : aux_sym_5701 S (auxDef_4254 fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) i :=
  aux_sym_9211 (T := aux_sym_123 (· + 2) f) fun _ h _ m x l => (aux_sym_123 (· + 2) f).mono h m x (le_add_of_nonneg_left l)
instance h_step_8016 {u : ℕ → ℕ} [aux_sym_5701 S (aux_sym_4373 (↑) u) i] : aux_sym_5701 S (auxDef_4254 fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i :=
  aux_sym_9211 (T := aux_sym_4373 (↑) u) fun _ h _ m X l => by
    exact_mod_cast (le_abs_self (u X : ℝ)).trans ((aux_sym_4373 (↑) u).mono h m X (by exact_mod_cast l))
instance h_step_20850 {u : ℕ → ℕ} [aux_sym_5701 S (aux_sym_4373 aux_sym_6544 u) i] : aux_sym_5701 S (auxDef_4254 fun c => ∀ X, u X ≤ (X + 2) ^ c) i :=
  aux_sym_9211 (T := aux_sym_4373 aux_sym_6544 u) fun _ h _ m X => by
    have := (le_abs_self (u X : ℝ)).trans ((aux_sym_4373 aux_sym_6544 u).mono h m X (le_add_of_nonneg_left X.cast_nonneg))
    rw [aux_sym_6544] at this; exact_mod_cast this
theorem aux_lem_31547 (h : ∀ x, 2 ≤ b x → |f x| ≤ b x) : aux_sym_5701 S (aux_sym_123 b f) 2 :=
  aux_sym_9211 (T := aux_sym_10453 (1 : ℕ)) fun _ l => (aux_sym_123 b f).mono (R := 1) (fun x m => (h x m).trans (pow_one _).ge) l
instance h_step_21515 [aux_sym_5701 S (aux_sym_123 b f) i] [aux_sym_5701 S (aux_sym_123 b g) j] : aux_sym_5701 S (aux_sym_123 b fun x => f x + g x) (Nat.add 1 (Nat.add i j)) :=
  aux_sym_3485 (T := aux_sym_123 b f) (U := aux_sym_123 b g) fun R h h' => (aux_sym_123 b _).mono (fun x m => (abs_add_le _ _).trans (by
    rw [pow_succ]; nlinarith [h x m, h' x m, (abs_nonneg _).trans (h x m)])) (aux_sym_9569 R).2.2
instance h_step_33711 [aux_sym_5701 S (aux_sym_123 b f) i] [aux_sym_5701 S (aux_sym_123 b g) j] : aux_sym_5701 S (aux_sym_123 b fun x => f x * g x) (Nat.add 1 (Nat.add i j)) :=
  aux_sym_3485 (T := aux_sym_123 b f) (U := aux_sym_123 b g) fun R h h' => (aux_sym_123 b _).mono (fun x m => (abs_mul _ _).trans_le (by
    rw [pow_add]; exact mul_le_mul (h x m) (h' x m) (abs_nonneg _) ((abs_nonneg _).trans (h x m)))) (aux_sym_9569 R).1
instance h_step_5596 [aux_sym_5701 S (aux_sym_123 b f) i] [aux_sym_5701 S (aux_sym_10453 n) j] : aux_sym_5701 S (aux_sym_123 b fun x => f x ^ n) (Nat.add 1 (Nat.add i j)) :=
  aux_sym_3485 (T := aux_sym_123 b f) (U := aux_sym_10453 n) fun R h h' => (aux_sym_123 b _).mono (fun x m => (abs_pow _ _).trans_le (by
    rw [pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h x m) n)) ((Nat.mul_le_mul_left R h').trans (aux_sym_9569 R).2.1)
instance h_step_42997 [h : aux_sym_5701 S (aux_sym_4373 b u) i] : aux_sym_5701 S (aux_sym_123 b fun x => u x) i := h
instance h_step_50200 : aux_sym_5701 S (aux_sym_123 (· + 2) fun x : ℝ => x) 2 := aux_lem_31547 fun x m => by rw [abs_of_nonneg (by linarith)]; linarith
instance h_step_35552 {a : ℝ} [aux_sym_5701 S (aux_sym_10453 a) i] : aux_sym_5701 S (aux_sym_123 b fun _ => a) i := aux_sym_9211 (T := aux_sym_10453 a) fun R h x m =>
  le_trans h (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two m R))
theorem aux_lem_11975 [h : aux_sym_5701 S (aux_sym_123 b f) i] (e : ∀ x, (u x : ℝ) = f x) : aux_sym_5701 S (aux_sym_4373 b u) i := (congrArg (fun f => aux_sym_5701 S (aux_sym_123 b f) i) (funext e)).mpr h
theorem aux_lem_27162 [aux_sym_5701 S (aux_sym_4373 b v) i] (e : ∀ x, u x ≤ v x) : aux_sym_5701 S (aux_sym_4373 b u) i := aux_sym_9211 (T := aux_sym_4373 b v) fun _ h x m =>
  le_trans (by simpa using e x) (h x m)
instance h_step_52188 [aux_sym_5701 S (aux_sym_4373 b u) i] [aux_sym_5701 S (aux_sym_4373 b v) j] : aux_sym_5701 S (aux_sym_4373 b fun x => u x + v x) (Nat.add 1 (Nat.add i j)) :=
  aux_lem_11975 (h := h_step_21515) fun _ => Nat.cast_add _ _
instance h_step_13450 [aux_sym_5701 S (aux_sym_4373 b u) i] [aux_sym_5701 S (aux_sym_4373 b v) j] : aux_sym_5701 S (aux_sym_4373 b fun x => u x * v x) (Nat.add 1 (Nat.add i j)) :=
  aux_lem_11975 (h := h_step_33711) fun _ => Nat.cast_mul _ _
instance h_step_28386 [aux_sym_5701 S (aux_sym_4373 b u) i] [aux_sym_5701 S (aux_sym_10453 n) j] : aux_sym_5701 S (aux_sym_4373 b fun x => u x ^ n) (Nat.add 1 (Nat.add i j)) :=
  aux_lem_11975 (h := h_step_5596) fun _ => Nat.cast_pow _ _
instance h_step_23552 [aux_sym_5701 S (aux_sym_4373 b u) i] : aux_sym_5701 S (aux_sym_4373 b fun x => u x - v x) i := aux_lem_27162 fun _ => Nat.sub_le _ _
instance h_step_27385 [aux_sym_5701 S (aux_sym_4373 b u) i] : aux_sym_5701 S (aux_sym_4373 b fun x => u x / v x) i := aux_lem_27162 fun _ => Nat.div_le_self _ _
instance h_step_12110 [aux_sym_5701 S (aux_sym_4373 b fun x => u x + v x) i] : aux_sym_5701 S (aux_sym_4373 b fun x => max (u x) (v x)) i :=
  aux_lem_27162 (v := fun x => u x + v x) fun _ => max_le le_self_add le_add_self
instance h_step_37871 : aux_sym_5701 S (aux_sym_4373 (↑) fun X : ℕ => X) 2 := aux_lem_31547 fun X _ => (Nat.abs_cast X).le
instance h_step_53868 : aux_sym_5701 S (aux_sym_4373 aux_sym_6544 fun X : ℕ => X) 2 := aux_lem_31547 fun X _ => (Nat.abs_cast X).trans_le (le_add_of_nonneg_right zero_le_two)
instance alg_hom_eq_lem_367 [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (aux_sym_4373 b fun _ => n) i := h_step_35552
instance h_step_40479 {f : ℝ → ℝ} [aux_sym_5701 S (aux_sym_123 (fun x => x) f) i] : aux_sym_5701 S (auxDef_4254 fun c => ∀ x : ℝ, 2 ≤ x → f x ≤ x ^ c) i :=
  aux_sym_9211 (T := aux_sym_123 (fun x => x) f) fun _ h _ m x l => (le_abs_self _).trans ((aux_sym_123 (fun x => x) f).mono h m x l)
instance h_step_52208 : aux_sym_5701 S (aux_sym_123 (fun x => x) fun x : ℝ => x) 2 := aux_lem_31547 fun x m => (abs_of_nonneg (zero_le_two.trans m)).le
theorem aux_lem_26863 [h : aux_sym_5701 S (aux_sym_123 b g) i] (e : ∀ x, f x = g x) : aux_sym_5701 S (aux_sym_123 b f) i := funext e ▸ h
instance h_step_41088 [aux_sym_5701 S (aux_sym_123 b f) i] : aux_sym_5701 S (aux_sym_123 b fun x => -f x) i := aux_sym_9211 (T := aux_sym_123 b f) fun _ h x m => (abs_neg _).trans_le (h x m)
instance h_step_11409 [aux_sym_5701 S (aux_sym_123 b fun x => f x + -g x) i] : aux_sym_5701 S (aux_sym_123 b fun x => f x - g x) i := aux_lem_26863 fun _ => sub_eq_add_neg _ _
section
open Polynomial
variable {p q : ℝ[X]} {r s : ℕ[X]} {a : ℝ}
instance [aux_sym_5701 S (aux_sym_123 b fun x => p.eval (f x) + q.eval (f x)) i] : aux_sym_5701 S (aux_sym_123 b fun x => (p + q).eval (f x)) i := aux_lem_26863 fun _ => eval_add
instance [aux_sym_5701 S (aux_sym_123 b fun x => p.eval (f x) * q.eval (f x)) i] : aux_sym_5701 S (aux_sym_123 b fun x => (p * q).eval (f x)) i := aux_lem_26863 fun _ => eval_mul
instance [aux_sym_5701 S (aux_sym_123 b fun x => p.eval (f x) ^ n) i] : aux_sym_5701 S (aux_sym_123 b fun x => (p ^ n).eval (f x)) i := aux_lem_26863 fun _ => eval_pow _
instance [aux_sym_5701 S (aux_sym_123 b f) i] : aux_sym_5701 S (aux_sym_123 b fun x => X.eval (f x)) i := aux_lem_26863 fun _ => eval_X
instance [aux_sym_5701 S (aux_sym_10453 a) i] : aux_sym_5701 S (aux_sym_123 b fun x => (C a).eval (f x)) i := aux_lem_26863 (h := h_step_35552) fun _ => eval_C
instance : aux_sym_5701 S (aux_sym_123 b fun x => (1 : ℝ[X]).eval (f x)) 2 := aux_lem_26863 (h := h_step_35552) fun _ => eval_one
instance [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (aux_sym_123 b fun x => (n : ℝ[X]).eval (f x)) i := aux_lem_26863 (h := h_step_35552) fun _ => eval_natCast
instance [n.AtLeastTwo] [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (aux_sym_123 b fun x => (OfNat.ofNat n : ℝ[X]).eval (f x)) i :=
  aux_lem_26863 (g := fun _ => n) (h := h_step_35552) fun _ => eval_natCast
instance [aux_sym_5701 S (aux_sym_4373 b fun x => r.eval (u x) + s.eval (u x)) i] : aux_sym_5701 S (aux_sym_4373 b fun x => (r + s).eval (u x)) i := aux_lem_27162 fun _ => eval_add.le
instance [aux_sym_5701 S (aux_sym_4373 b fun x => r.eval (u x) * s.eval (u x)) i] : aux_sym_5701 S (aux_sym_4373 b fun x => (r * s).eval (u x)) i := aux_lem_27162 fun _ => eval_mul.le
instance [aux_sym_5701 S (aux_sym_4373 b fun x => r.eval (u x) ^ n) i] : aux_sym_5701 S (aux_sym_4373 b fun x => (r ^ n).eval (u x)) i := aux_lem_27162 fun _ => (eval_pow _).le
instance [aux_sym_5701 S (aux_sym_4373 b u) i] : aux_sym_5701 S (aux_sym_4373 b fun x => X.eval (u x)) i := aux_lem_27162 fun _ => eval_X.le
instance [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (aux_sym_4373 b fun x => (C n).eval (u x)) i := aux_lem_27162 (v := fun _ => n) fun _ => eval_C.le
instance : aux_sym_5701 S (aux_sym_4373 b fun x => (1 : ℕ[X]).eval (u x)) 2 := aux_lem_27162 (v := fun _ => 1) fun _ => eval_one.le
instance [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (aux_sym_4373 b fun x => (n : ℕ[X]).eval (u x)) i := aux_lem_27162 (v := fun _ => n) fun _ => eval_natCast.le
instance [n.AtLeastTwo] [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (aux_sym_4373 b fun x => (OfNat.ofNat n : ℕ[X]).eval (u x)) i :=
  aux_lem_27162 (v := fun _ => n) fun _ => eval_natCast.le
end
instance aux_decl_214 {g : ℕ → ℕ} {a : ℕ} [aux_sym_5701 S (aux_sym_4373 aux_sym_6544 g) i] [aux_sym_5701 S (aux_sym_10453 (max n a)) j] :
    aux_sym_5701 S (aux_sym_10453 (g^[n] a)) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  up (T := .aux_decl_157 fun M => g^[n] a ≤ (M + 2) ^ (M + 2)) (fun _ ⟨_, l, h⟩ => le_trans h (by gcongr; omega)) (x := aux_sym_3485 (T := aux_sym_4373 aux_sym_6544 g)
    (U := aux_sym_10453 (max n a)) fun R h h' => ⟨_, le_rfl, by
      have k : ∀ m, g^[m] a + 2 ≤ (R + 2) ^ (R + 2) ^ m := fun m => by
        induction m with
        | zero => simpa using le_of_max_le_right h'
        | succ m k =>
          have : g (g^[m] a) ≤ (g^[m] a + 2) ^ R := by
            have := (le_abs_self (g _ : ℝ)).trans (h (g^[m] a) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            rw [aux_sym_6544] at this; exact_mod_cast this
          rw [Function.iterate_succ_apply', pow_succ _ m, pow_mul]
          refine le_trans ?_ (Nat.pow_le_pow_left k _)
          rw [pow_add]
          have := Nat.mul_le_mul_left ((g^[m] a + 2) ^ R) (Nat.pow_le_pow_left (Nat.le_add_left 2 (g^[m] a)) 2)
          have := Nat.one_le_pow R (g^[m] a + 2) (Nat.succ_pos _)
          omega
      exact le_self_add.trans ((k n).trans (aux_sym_6826 (by have := (aux_sym_9569 R).2.2; omega) (aux_sym_6826 le_rfl (le_of_max_le_left h'))))⟩)
end aux_sym_5701
def aux_sym_5800 (f : ℕ → ℕ) : Prop := aux_sym_2678 (auxDef_4254 fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c) 0 aux_sym_10453 fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c
def aux_sym_8100 (f : ℕ → ℕ) : Prop := aux_sym_2678 (auxDef_4254 fun c => ∀ X, f X ≤ (X + 2) ^ c) 0 aux_sym_10453 fun c => ∀ X, f X ≤ (X + 2) ^ c
namespace aux_sym_5800
variable {u v : ℕ → ℕ}
theorem const (n : ℕ) : aux_sym_5800 fun _ => n := aux_lem_7949 ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem aux_decl_6 : aux_sym_5800 fun X => X := aux_lem_7949 ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul (h : aux_sym_5800 u) (h' : aux_sym_5800 v) : aux_sym_5800 fun X => u X * v X := let ⟨c, a⟩ := h.aux_sym_6542; let ⟨d, b⟩ := h'.aux_sym_6542
  aux_lem_7949 ⟨c + d, fun X l => pow_add X c d ▸ Nat.mul_le_mul (a X l) (b X l)⟩
theorem pow (n : ℕ) (h : aux_sym_5800 u) : aux_sym_5800 fun X => u X ^ n := let ⟨c, a⟩ := h.aux_sym_6542
  aux_lem_7949 ⟨c * n, fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (a X l) n⟩
theorem add (h : aux_sym_5800 u) (h' : aux_sym_5800 v) : aux_sym_5800 fun X => u X + v X := let ⟨c, a⟩ := h.aux_sym_6542; let ⟨d, b⟩ := h'.aux_sym_6542
  aux_lem_7949 ⟨c + d + 1, fun X l => by
    have a := (a X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have b := (b X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [pow_succ]; nlinarith⟩
end aux_sym_5800

end aux_sym_4729.aux_sym_10314
