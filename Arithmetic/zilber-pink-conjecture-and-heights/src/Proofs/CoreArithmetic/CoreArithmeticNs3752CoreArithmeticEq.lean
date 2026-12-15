import Proofs.CombinatoricsGraph.CoreArithmeticNs3752MatrixLinearNs2282

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752
open Filter
def IsCoreArithmeticEqPred908 (P : ℕ → Prop) : CoreArithmeticNs2664 := ⟨fun R => ∀ c ≥ R, P c, fun h l c m => h c (l.trans m)⟩
def CombinatoricsGraphNs8 {α : Type} (b f : α → ℝ) : CoreArithmeticNs2664 := ⟨fun R => ∀ x, 2 ≤ b x → |f x| ≤ b x ^ R, fun h l x m =>
  (h x m).trans (pow_le_pow_right₀ (one_le_two.trans m) l)⟩
def polynomial_rings_not_lem_24 (X : ℕ) : ℝ := X + 2
def MatrixLinearNs1132 {α : Type} (b : α → ℝ) (f : α → ℕ) : CoreArithmeticNs2664 := CombinatoricsGraphNs8 b fun x => f x
variable [Sc] {S : CoreArithmeticNs2664} {i j n : ℕ} {P Q : ℕ → Prop} {α : Type} {b f g : α → ℝ} {u v : α → ℕ}
theorem core_arithmetic_eventually_lem_74 (h : ∀ᶠ c in atTop, P c) : WittSubspaceNs304 (IsCoreArithmeticEqPred908 P) 0 CoreArithmeticNs3798 P := .convexMeasureDef_16 h.exists fun R s => ⟨R, le_refl R, s R le_rfl⟩
theorem polynomial_rings_eventually_lem_32 (h : ∀ᶠ c in atTop, P c) : WittSubspaceNs304 (IsCoreArithmeticEqPred908 P) 0 CoreArithmeticNs3798 fun a => ∀ c ≥ a, P c := .convexMeasureDef_16 (eventually_atTop.1 h) fun R s => ⟨R, le_refl R, s⟩
theorem deriv_norm_eventually_lem {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : WittSubspaceNs304 (IsCoreArithmeticEqPred908 fun c => ∀ e ≤ n, P e c) 0 CoreArithmeticNs3798 fun c => ∀ e ≤ n, P e c :=
  core_arithmetic_eventually_lem_74 ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e)
theorem core_arithmetic_eq_lem_6160 (h : ∃ c, P c) : WittSubspaceNs304 (IsCoreArithmeticEqPred908 P) 0 CoreArithmeticNs3798 P := .convexMeasureDef_16 h fun R s => ⟨R, le_refl R, s R le_rfl⟩
namespace AbelianHeightsNs314
instance h_step_hyp_38364 [AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 P) i] [AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 Q) j] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => P c ∧ Q c) (Nat.add i j) :=
  core_arithmetic_mem_lem_1114 (T := (IsCoreArithmeticEqPred908 P).core_arithmetic_eq_lem_264 (IsCoreArithmeticEqPred908 Q)) fun _ h c m => ⟨h.1 c m, h.2 c m⟩
instance h_step_hyp_9320 [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => n ≤ c) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 n) fun _ h _ m => le_trans h m
instance h_step_hyp_456 [AbelianHeightsNs314 S (CoreArithmeticNs3798 n.succ) i] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => n < c) i := h_step_hyp_9320
instance h_step_hyp_19846 {P : ℕ → ℕ → Prop} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] [y : ∀ e, AbelianHeightsNs314 (S.core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 e)) (IsCoreArithmeticEqPred908 (P e)) j] :
    AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => ∀ e ≤ n, P e c) (Nat.add j i) := ⟨fun R h c m e l =>
  (y e).le _ ⟨S.mono h (matrix_linear_le_lem_576 i R), le_trans l (x.le R h)⟩ c ((inj_eq_lem_186 j i R).ge.trans m)⟩
instance h_step_hyp_20872 {f : ℝ → ℝ} [AbelianHeightsNs314 S (CombinatoricsGraphNs8 (· + 2) f) i] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) i :=
  core_arithmetic_mem_lem_1114 (T := CombinatoricsGraphNs8 (· + 2) f) fun _ h _ m x l => (CombinatoricsGraphNs8 (· + 2) f).mono h m x (le_add_of_nonneg_left l)
instance val_fld_1004 {u : ℕ → ℕ} [AbelianHeightsNs314 S (MatrixLinearNs1132 (↑) u) i] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i :=
  core_arithmetic_mem_lem_1114 (T := MatrixLinearNs1132 (↑) u) fun _ h _ m X l => by
    exact_mod_cast (le_abs_self (u X : ℝ)).trans ((MatrixLinearNs1132 (↑) u).mono h m X (by exact_mod_cast l))
instance h_step_hyp_23540 {u : ℕ → ℕ} [AbelianHeightsNs314 S (MatrixLinearNs1132 polynomial_rings_not_lem_24 u) i] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => ∀ X, u X ≤ (X + 2) ^ c) i :=
  core_arithmetic_mem_lem_1114 (T := MatrixLinearNs1132 polynomial_rings_not_lem_24 u) fun _ h _ m X => by
    have := (le_abs_self (u X : ℝ)).trans ((MatrixLinearNs1132 polynomial_rings_not_lem_24 u).mono h m X (le_add_of_nonneg_left X.cast_nonneg))
    rw [polynomial_rings_not_lem_24] at this; exact_mod_cast this
theorem core_arithmetic_eq_of_abs_lem_68 (h : ∀ x, 2 ≤ b x → |f x| ≤ b x) : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) 2 :=
  core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (1 : ℕ)) fun _ l => (CombinatoricsGraphNs8 b f).mono (R := 1) (fun x m => (h x m).trans (pow_one _).ge) l
instance h_step_hyp_24284 [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i] [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b g) j] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => f x + g x) (Nat.add 1 (Nat.add i j)) :=
  val_sum_le_lem_4 (T := CombinatoricsGraphNs8 b f) (U := CombinatoricsGraphNs8 b g) fun R h h' => (CombinatoricsGraphNs8 b _).mono (fun x m => (abs_add_le _ _).trans (by
    rw [pow_succ]; nlinarith [h x m, h' x m, (abs_nonneg _).trans (h x m)])) (tensorPower R).2.2
instance h_step_hyp_38178 [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i] [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b g) j] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => f x * g x) (Nat.add 1 (Nat.add i j)) :=
  val_sum_le_lem_4 (T := CombinatoricsGraphNs8 b f) (U := CombinatoricsGraphNs8 b g) fun R h h' => (CombinatoricsGraphNs8 b _).mono (fun x m => (abs_mul _ _).trans_le (by
    rw [pow_add]; exact mul_le_mul (h x m) (h' x m) (abs_nonneg _) ((abs_nonneg _).trans (h x m)))) (tensorPower R).1
instance h_step_hyp_6398 [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i] [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) j] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => f x ^ n) (Nat.add 1 (Nat.add i j)) :=
  val_sum_le_lem_4 (T := CombinatoricsGraphNs8 b f) (U := CoreArithmeticNs3798 n) fun R h h' => (CombinatoricsGraphNs8 b _).mono (fun x m => (abs_pow _ _).trans_le (by
    rw [pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h x m) n)) ((Nat.mul_le_mul_left R h').trans (tensorPower R).2.1)
instance h_step_hyp_48582 [h : AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => u x) i := h
instance h_step_hyp_56704 : AbelianHeightsNs314 S (CombinatoricsGraphNs8 (· + 2) fun x : ℝ => x) 2 := core_arithmetic_eq_of_abs_lem_68 fun x m => by rw [abs_of_nonneg (by linarith)]; linarith
instance h_step_hyp_40272 {a : ℝ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun _ => a) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 a) fun R h x m =>
  le_trans h (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two m R))
theorem core_arithmetic_le_lem_2472 [h : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i] (e : ∀ x, (u x : ℝ) = f x) : AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i := (congrArg (fun f => AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i) (funext e)).mpr h
theorem core_arithmetic_eq_lem_21030 [AbelianHeightsNs314 S (MatrixLinearNs1132 b v) i] (e : ∀ x, u x ≤ v x) : AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i := core_arithmetic_mem_lem_1114 (T := MatrixLinearNs1132 b v) fun _ h x m =>
  le_trans (by simpa using e x) (h x m)
instance val_fld_6308 [AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i] [AbelianHeightsNs314 S (MatrixLinearNs1132 b v) j] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => u x + v x) (Nat.add 1 (Nat.add i j)) :=
  core_arithmetic_le_lem_2472 (h := h_step_hyp_24284) fun _ => Nat.cast_add _ _
instance val_fld_1680 [AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i] [AbelianHeightsNs314 S (MatrixLinearNs1132 b v) j] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => u x * v x) (Nat.add 1 (Nat.add i j)) :=
  core_arithmetic_le_lem_2472 (h := h_step_hyp_38178) fun _ => Nat.cast_mul _ _
instance val_fld_3476 [AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i] [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) j] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => u x ^ n) (Nat.add 1 (Nat.add i j)) :=
  core_arithmetic_le_lem_2472 (h := h_step_hyp_6398) fun _ => Nat.cast_pow _ _
instance h_step_hyp_26618 [AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => u x - v x) i := core_arithmetic_eq_lem_21030 fun _ => Nat.sub_le _ _
instance h_step_hyp_31036 [AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => u x / v x) i := core_arithmetic_eq_lem_21030 fun _ => Nat.div_le_self _ _
instance h_step_hyp_13728 [AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => u x + v x) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => max (u x) (v x)) i :=
  core_arithmetic_eq_lem_21030 (v := fun x => u x + v x) fun _ => max_le le_self_add le_add_self
instance val_fld_4612 : AbelianHeightsNs314 S (MatrixLinearNs1132 (↑) fun X : ℕ => X) 2 := core_arithmetic_eq_of_abs_lem_68 fun X _ => (Nat.abs_cast X).le
instance h_step_hyp_60886 : AbelianHeightsNs314 S (MatrixLinearNs1132 polynomial_rings_not_lem_24 fun X : ℕ => X) 2 := core_arithmetic_eq_of_abs_lem_68 fun X _ => (Nat.abs_cast X).trans_le (le_add_of_nonneg_right zero_le_two)
instance deg_exists_lem_12 [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun _ => n) i := h_step_hyp_40272
instance h_step_hyp_45842 {f : ℝ → ℝ} [AbelianHeightsNs314 S (CombinatoricsGraphNs8 (fun x => x) f) i] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => ∀ x : ℝ, 2 ≤ x → f x ≤ x ^ c) i :=
  core_arithmetic_mem_lem_1114 (T := CombinatoricsGraphNs8 (fun x => x) f) fun _ h _ m x l => (le_abs_self _).trans ((CombinatoricsGraphNs8 (fun x => x) f).mono h m x l)
instance h_step_hyp_58992 : AbelianHeightsNs314 S (CombinatoricsGraphNs8 (fun x => x) fun x : ℝ => x) 2 := core_arithmetic_eq_of_abs_lem_68 fun x m => (abs_of_nonneg (zero_le_two.trans m)).le
theorem core_arithmetic_eq_lem_20762 [h : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b g) i] (e : ∀ x, f x = g x) : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i := funext e ▸ h
instance h_step_hyp_46520 [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => -f x) i := core_arithmetic_mem_lem_1114 (T := CombinatoricsGraphNs8 b f) fun _ h x m => (abs_neg _).trans_le (h x m)
instance h_step_hyp_12928 [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => f x + -g x) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => f x - g x) i := core_arithmetic_eq_lem_20762 fun _ => sub_eq_add_neg _ _
section
open Polynomial
variable {p q : ℝ[X]} {r s : ℕ[X]} {a : ℝ}
instance [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => p.eval (f x) + q.eval (f x)) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => (p + q).eval (f x)) i := core_arithmetic_eq_lem_20762 fun _ => eval_add
instance [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => p.eval (f x) * q.eval (f x)) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => (p * q).eval (f x)) i := core_arithmetic_eq_lem_20762 fun _ => eval_mul
instance [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => p.eval (f x) ^ n) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => (p ^ n).eval (f x)) i := core_arithmetic_eq_lem_20762 fun _ => eval_pow _
instance [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b f) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => X.eval (f x)) i := core_arithmetic_eq_lem_20762 fun _ => eval_X
instance [AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => (C a).eval (f x)) i := core_arithmetic_eq_lem_20762 (h := h_step_hyp_40272) fun _ => eval_C
instance : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => (1 : ℝ[X]).eval (f x)) 2 := core_arithmetic_eq_lem_20762 (h := h_step_hyp_40272) fun _ => eval_one
instance [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => (n : ℝ[X]).eval (f x)) i := core_arithmetic_eq_lem_20762 (h := h_step_hyp_40272) fun _ => eval_natCast
instance [n.AtLeastTwo] [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun x => (OfNat.ofNat n : ℝ[X]).eval (f x)) i :=
  core_arithmetic_eq_lem_20762 (g := fun _ => n) (h := h_step_hyp_40272) fun _ => eval_natCast
instance [AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => r.eval (u x) + s.eval (u x)) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => (r + s).eval (u x)) i := core_arithmetic_eq_lem_21030 fun _ => eval_add.le
instance [AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => r.eval (u x) * s.eval (u x)) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => (r * s).eval (u x)) i := core_arithmetic_eq_lem_21030 fun _ => eval_mul.le
instance [AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => r.eval (u x) ^ n) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => (r ^ n).eval (u x)) i := core_arithmetic_eq_lem_21030 fun _ => (eval_pow _).le
instance [AbelianHeightsNs314 S (MatrixLinearNs1132 b u) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => X.eval (u x)) i := core_arithmetic_eq_lem_21030 fun _ => eval_X.le
instance [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => (C n).eval (u x)) i := core_arithmetic_eq_lem_21030 (v := fun _ => n) fun _ => eval_C.le
instance : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => (1 : ℕ[X]).eval (u x)) 2 := core_arithmetic_eq_lem_21030 (v := fun _ => 1) fun _ => eval_one.le
instance [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => (n : ℕ[X]).eval (u x)) i := core_arithmetic_eq_lem_21030 (v := fun _ => n) fun _ => eval_natCast.le
instance [n.AtLeastTwo] [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b fun x => (OfNat.ofNat n : ℕ[X]).eval (u x)) i :=
  core_arithmetic_eq_lem_21030 (v := fun _ => n) fun _ => eval_natCast.le
end
instance abs_le_lem_10 {g : ℕ → ℕ} {a : ℕ} [AbelianHeightsNs314 S (MatrixLinearNs1132 polynomial_rings_not_lem_24 g) i] [AbelianHeightsNs314 S (CoreArithmeticNs3798 (max n a)) j] :
    AbelianHeightsNs314 S (CoreArithmeticNs3798 (g^[n] a)) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  up (T := .convexMeasureDef_16 fun M => g^[n] a ≤ (M + 2) ^ (M + 2)) (fun _ ⟨_, l, h⟩ => le_trans h (by gcongr; omega)) (x := val_sum_le_lem_4 (T := MatrixLinearNs1132 polynomial_rings_not_lem_24 g)
    (U := CoreArithmeticNs3798 (max n a)) fun R h h' => ⟨_, le_rfl, by
      have k : ∀ m, g^[m] a + 2 ≤ (R + 2) ^ (R + 2) ^ m := fun m => by
        induction m with
        | zero => simpa using le_of_max_le_right h'
        | succ m k =>
          have : g (g^[m] a) ≤ (g^[m] a + 2) ^ R := by
            have := (le_abs_self (g _ : ℝ)).trans (h (g^[m] a) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            rw [polynomial_rings_not_lem_24] at this; exact_mod_cast this
          rw [Function.iterate_succ_apply', pow_succ _ m, pow_mul]
          refine le_trans ?_ (Nat.pow_le_pow_left k _)
          rw [pow_add]
          have := Nat.mul_le_mul_left ((g^[m] a + 2) ^ R) (Nat.pow_le_pow_left (Nat.le_add_left 2 (g^[m] a)) 2)
          have := Nat.one_le_pow R (g^[m] a + 2) (Nat.succ_pos _)
          omega
      exact le_self_add.trans ((k n).trans (matrix_linear_le_lem_1514 (by have := (tensorPower R).2.2; omega) (matrix_linear_le_lem_1514 le_rfl (le_of_max_le_left h'))))⟩)
end AbelianHeightsNs314
def PolynomialRingsNs1260 (f : ℕ → ℕ) : Prop := WittSubspaceNs304 (IsCoreArithmeticEqPred908 fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c) 0 CoreArithmeticNs3798 fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c
def CoreArithmeticNs3006 (f : ℕ → ℕ) : Prop := WittSubspaceNs304 (IsCoreArithmeticEqPred908 fun c => ∀ X, f X ≤ (X + 2) ^ c) 0 CoreArithmeticNs3798 fun c => ∀ X, f X ≤ (X + 2) ^ c
namespace PolynomialRingsNs1260
variable {u v : ℕ → ℕ}
theorem const (n : ℕ) : PolynomialRingsNs1260 fun _ => n := core_arithmetic_eq_lem_6160 ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem polynomial_rings_eq_lem_6 : PolynomialRingsNs1260 fun X => X := core_arithmetic_eq_lem_6160 ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul (h : PolynomialRingsNs1260 u) (h' : PolynomialRingsNs1260 v) : PolynomialRingsNs1260 fun X => u X * v X := let ⟨c, a⟩ := h.core_arithmetic_eq_lem_15082; let ⟨d, b⟩ := h'.core_arithmetic_eq_lem_15082
  core_arithmetic_eq_lem_6160 ⟨c + d, fun X l => pow_add X c d ▸ Nat.mul_le_mul (a X l) (b X l)⟩
theorem pow (n : ℕ) (h : PolynomialRingsNs1260 u) : PolynomialRingsNs1260 fun X => u X ^ n := let ⟨c, a⟩ := h.core_arithmetic_eq_lem_15082
  core_arithmetic_eq_lem_6160 ⟨c * n, fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (a X l) n⟩
theorem add (h : PolynomialRingsNs1260 u) (h' : PolynomialRingsNs1260 v) : PolynomialRingsNs1260 fun X => u X + v X := let ⟨c, a⟩ := h.core_arithmetic_eq_lem_15082; let ⟨d, b⟩ := h'.core_arithmetic_eq_lem_15082
  core_arithmetic_eq_lem_6160 ⟨c + d + 1, fun X l => by
    have a := (a X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have b := (b X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [pow_succ]; nlinarith⟩
end PolynomialRingsNs1260

end PureShimuraBounds.CoreArithmeticNs3752
