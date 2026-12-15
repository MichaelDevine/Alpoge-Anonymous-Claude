import Proofs.PolynomialRings.PolynomialRingsNs1080Abs184
set_option autoImplicit false
namespace PolynomialRingsNs1080.CoreArithmeticNs2698
open CoreArithmeticNs1040
abbrev MatrixLinearNs98 (M : MatrixLinearNs1644) (f : ℕ → ℕ → ℕ) (x y : M.T .n) : M.T .n := M.ap (a := .n) (b := .n) (c := .n) f x y
def R (f : ℕ → ℕ → ℕ) : Prop := PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ a b, MatrixLinearNs98 M f (val_iff_lem_8 M a) (val_iff_lem_8 M b) = val_iff_lem_8 M (f a b)
abbrev MatrixLinearNs352 (t : ∀ M : MatrixLinearNs1644, ConvexMeasureNs1330 M [.n, .n] → M.T .n) : Prop := WittSubspaceNs282 (MatrixLinearNs2678 := MatrixLinearNs2678) [AbsAbsVariant.n, AbsAbsVariant.n] AbsAbsVariant.n t
theorem core_arithmetic_eq_lem_9912 : MatrixLinearNs352 fun _ e => e.2.1 := (WittSubspaceNs282.IsMatrixLinearExistsPred212 AbsAbsVariant.n (WittSubspaceNs282.hd (MatrixLinearNs2678 := MatrixLinearNs2678) [] AbsAbsVariant.n) :)
theorem polynomial_rings_eq_lem_72 : MatrixLinearNs352 fun _ e => e.1 := WittSubspaceNs282.hd [AbsAbsVariant.n] AbsAbsVariant.n
theorem MatrixLinearSizeNs : MatrixLinearNs352 fun M _ => val_iff_lem_8 M 0 := WittSubspaceNs282.matrix_linear_le_lem_368 (MatrixLinearNs2678 := MatrixLinearNs2678) [AbsAbsVariant.n, AbsAbsVariant.n] AbsAbsVariant.n (0 : ℕ)
variable {t u : ∀ M : MatrixLinearNs1644, ConvexMeasureNs1330 M [.n, .n] → M.T .n} {f g h p : ℕ → ℕ → ℕ}
theorem core_arithmetic_eq_lem_246 (f : ℕ → ℕ → ℕ) (a : MatrixLinearNs352 t) (b : MatrixLinearNs352 u) : MatrixLinearNs352 fun M e => MatrixLinearNs98 M f (t M e) (u M e) := (WittSubspaceNs282.ap (MatrixLinearNs2678 := MatrixLinearNs2678) (a := AbsAbsVariant.n) (b := AbsAbsVariant.n) (c := AbsAbsVariant.n) f a b :)
theorem ev (a : MatrixLinearNs352 t) (b : MatrixLinearNs352 u) (e : ∀ x y : ℕ, t (CoreArithmeticNs2152 MatrixLinearNs2678) (y, x, ()) = u (CoreArithmeticNs2152 MatrixLinearNs2678) (y, x, ())) : PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ x y : M.T AbsAbsVariant.n, t M (y, x, ()) = u M (y, x, ()) :=
  ⟨_, (PolynomialRingsNs1076.eq a b).all.all, e, fun _ h => h⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (M : MatrixLinearNs1644) (a : ℕ) : val_iff_lem_8 M (a + 1) = MatrixLinearNs98 M (fun a _ => a + 1) (val_iff_lem_8 M a) (val_iff_lem_8 M a) := Function.iterate_succ_apply' _ _ _
theorem computable_eq_lem_10 : R fun a _ => a := (ev (core_arithmetic_eq_lem_246 (fun a _ => a) core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) core_arithmetic_eq_lem_9912 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem snd : R fun _ b => b := (ev (core_arithmetic_eq_lem_246 (fun _ b => b) core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) polynomial_rings_eq_lem_72 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem polynomial_rings_eq_lem_776 : R fun _ _ => 0 := (ev (core_arithmetic_eq_lem_246 (fun _ _ => 0) core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) MatrixLinearSizeNs fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem polynomial_rings_eq_lem_4378 : R fun a _ => a + 1 := (ev (core_arithmetic_eq_lem_246 (fun a _ => a + 1) core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) (core_arithmetic_eq_lem_246 (fun a _ => a + 1) core_arithmetic_eq_lem_9912 core_arithmetic_eq_lem_9912) fun _ _ => rfl).mono fun M e a _ => (e _ _).trans (matrix_linear_eq_of_mvpoly_poly_lem_4 M a).symm
theorem R.computable_eq_lem_48 (a : R f) (b : R g) (c : R h) : R fun x y => f (g x y) (h x y) :=
  ((ev (core_arithmetic_eq_lem_246 (fun x y => f (g x y) (h x y)) core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) (core_arithmetic_eq_lem_246 f (core_arithmetic_eq_lem_246 g core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) (core_arithmetic_eq_lem_246 h core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72)) fun _ _ => rfl).core_arithmetic_eq_lem_264 (a.core_arithmetic_eq_lem_264 (b.core_arithmetic_eq_lem_264 c))).mono fun M e x y =>
    (e.1 _ _).trans ((congrArg₂ (MatrixLinearNs98 M f) (e.2.2.1 x y) (e.2.2.2 x y)).trans (e.2.1 _ _))
theorem R.convexMeasureDef_16 (a : R f) (e : ∀ x y, g x y = f x y) : R g := (funext₂ e : g = f) ▸ a
theorem matrixMatrixDef_14 (a : R f) (b : R g) (c : R p) (e0 : ∀ x, h x 0 = f x x) (e1 : ∀ x y, h x (y + 1) = g (p x y) (h x y)) : R h :=
  (((ev (core_arithmetic_eq_lem_246 h core_arithmetic_eq_lem_9912 MatrixLinearSizeNs) (core_arithmetic_eq_lem_246 f core_arithmetic_eq_lem_9912 core_arithmetic_eq_lem_9912) fun x _ => e0 x).core_arithmetic_eq_lem_264 (ev (core_arithmetic_eq_lem_246 h core_arithmetic_eq_lem_9912 (core_arithmetic_eq_lem_246 (fun a _ => a + 1) polynomial_rings_eq_lem_72 polynomial_rings_eq_lem_72)) (core_arithmetic_eq_lem_246 g (core_arithmetic_eq_lem_246 p core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) (core_arithmetic_eq_lem_246 h core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72)) e1)).core_arithmetic_eq_lem_264 (a.core_arithmetic_eq_lem_264 (b.core_arithmetic_eq_lem_264 c))).mono
    fun M e x y => by
      induction y with
      | zero => exact (e.1.1 _ (val_iff_lem_8 M 0)).trans ((e.2.1 x x).trans (congrArg _ (e0 x).symm))
      | succ y ih =>
        rw [matrix_linear_eq_of_mvpoly_poly_lem_4, e1]
        exact (e.1.2 _ _).trans ((congrArg₂ (MatrixLinearNs98 M g) (e.2.2.2 x y) ih).trans (e.2.2.1 _ _))
theorem add : R (· + ·) := matrixMatrixDef_14 computable_eq_lem_10 (polynomial_rings_eq_lem_4378.computable_eq_lem_48 snd snd) computable_eq_lem_10 (fun _ => rfl) fun _ _ => rfl
theorem mul : R (· * ·) := matrixMatrixDef_14 polynomial_rings_eq_lem_776 (add.computable_eq_lem_48 snd computable_eq_lem_10) computable_eq_lem_10 (fun _ => rfl) fun _ _ => rfl
theorem core_arithmetic_prop_lem_12 : R (· - ·) := matrixMatrixDef_14 computable_eq_lem_10 (matrixMatrixDef_14 (h := fun _ b => b - 1) polynomial_rings_eq_lem_776 computable_eq_lem_10 snd (fun _ => rfl) fun _ _ => rfl) computable_eq_lem_10 (fun _ => rfl) fun _ _ => rfl
theorem mvpoly_poly_eq_lem_28 : R Nat.pair := by
  have o := polynomial_rings_eq_lem_4378.computable_eq_lem_48 polynomial_rings_eq_lem_776 polynomial_rings_eq_lem_776
  have i := core_arithmetic_prop_lem_12.computable_eq_lem_48 o (core_arithmetic_prop_lem_12.computable_eq_lem_48 snd computable_eq_lem_10)
  refine (add.computable_eq_lem_48 (mul.computable_eq_lem_48 (core_arithmetic_prop_lem_12.computable_eq_lem_48 o i) (add.computable_eq_lem_48 (mul.computable_eq_lem_48 snd snd) computable_eq_lem_10)) (mul.computable_eq_lem_48 i (add.computable_eq_lem_48 (add.computable_eq_lem_48 (mul.computable_eq_lem_48 computable_eq_lem_10 computable_eq_lem_10) computable_eq_lem_10) snd))).convexMeasureDef_16 fun x y => ?_
  rw [Nat.pair]
  split_ifs with l
  · simp [show 1 - (y - x) = 0 by omega]
  · simp [show y - x = 0 by omega]
theorem core_arithmetic_eq_lem_90 {l : ℕ → ℕ} (a : R f) (e : ∀ x y, l (Nat.pair x y) = f x y) : R fun x _ => l x :=
  (((ev (core_arithmetic_eq_lem_246 (fun x _ => l x) core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) (core_arithmetic_eq_lem_246 (fun x _ => l x) core_arithmetic_eq_lem_9912 core_arithmetic_eq_lem_9912) fun _ _ => rfl).core_arithmetic_eq_lem_264 (ev (core_arithmetic_eq_lem_246 (fun x _ => l x) (core_arithmetic_eq_lem_246 Nat.pair core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) (core_arithmetic_eq_lem_246 Nat.pair core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72)) (core_arithmetic_eq_lem_246 f core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72) e)).core_arithmetic_eq_lem_264
    (a.core_arithmetic_eq_lem_264 mvpoly_poly_eq_lem_28)).mono fun M q x y => by
      obtain ⟨⟨b, c⟩, rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = x := ⟨_, Nat.pair_unpair x⟩
      refine (q.1.1 _ _).trans ?_
      show MatrixLinearNs98 M _ (val_iff_lem_8 M (b.pair c)) (val_iff_lem_8 M (b.pair c)) = val_iff_lem_8 M (l (b.pair c))
      rw [e, ← q.2.2 b c]
      exact (q.1.2 _ _).trans (q.2.1 b c)
theorem deriv_val_exists_of_mvpoly_poly_lem {l : ℕ → ℕ} (a : Nat.Primrec l) : R fun x _ => l x := by
  have le : R fun x _ => x.unpair.1 := core_arithmetic_eq_lem_90 computable_eq_lem_10 fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have sum_le_lem_556 : R fun x _ => x.unpair.2 := core_arithmetic_eq_lem_90 snd fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  induction a with
  | zero => exact polynomial_rings_eq_lem_776
  | succ => exact polynomial_rings_eq_lem_4378
  | left => exact le
  | right => exact sum_le_lem_556
  | pair _ _ a b => exact mvpoly_poly_eq_lem_28.computable_eq_lem_48 a b
  | comp _ _ a b => exact a.computable_eq_lem_48 b b
  | @prec f g _ _ a b =>
    exact (matrixMatrixDef_14 (h := fun z n => n.rec (f z) fun y IH => g (z.pair (y.pair IH))) a (b.computable_eq_lem_48 (mvpoly_poly_eq_lem_28.computable_eq_lem_48 le (mvpoly_poly_eq_lem_28.computable_eq_lem_48 sum_le_lem_556 snd)) snd) mvpoly_poly_eq_lem_28 (fun _ => rfl)
      fun x y => (congrArg (fun q : ℕ × ℕ => g (q.1.pair (q.2.pair _))) (Nat.unpair_pair x y)).symm).computable_eq_lem_48 le sum_le_lem_556

theorem rep : PolynomialRingsNs1080.IsPolynomialRingsEqPred18 := by
  refine ⟨fun f a => ((deriv_val_exists_of_mvpoly_poly_lem (Primrec₂.unpaired'.2 a)).computable_eq_lem_48 mvpoly_poly_eq_lem_28 mvpoly_poly_eq_lem_28).convexMeasureDef_16 fun x y => (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair x y)).symm, ?_⟩
  have z := PolynomialRingsNs1076.matrix_linear_iff_lem_120 (MatrixLinearNs2678 := MatrixLinearNs2678) (a := AbsAbsVariant.n) (b := AbsAbsVariant.n) (· < ·) core_arithmetic_eq_lem_9912 MatrixLinearSizeNs
  have a := PolynomialRingsNs1076.matrix_linear_iff_lem_120 (MatrixLinearNs2678 := MatrixLinearNs2678) (a := AbsAbsVariant.n) (b := AbsAbsVariant.n) (· < ·) core_arithmetic_eq_lem_9912 (core_arithmetic_eq_lem_246 (fun a _ => a + 1) polynomial_rings_eq_lem_72 polynomial_rings_eq_lem_72)
  have b := PolynomialRingsNs1076.matrix_linear_iff_lem_120 (MatrixLinearNs2678 := MatrixLinearNs2678) (a := AbsAbsVariant.n) (b := AbsAbsVariant.n) (· < ·) core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72
  have c := PolynomialRingsNs1076.eq core_arithmetic_eq_lem_9912 polynomial_rings_eq_lem_72
  refine ⟨_, (z.not.and ((a.and (b.not.and c.not)).not.and ((b.and a.not).not.and (c.and a.not).not))).all.all, fun (x y : ℕ) => ?_, fun M e x n => ?_⟩
  · show ¬ x < 0 ∧ ¬ (x < y + 1 ∧ ¬ x < y ∧ ¬ x = y) ∧ ¬ (x < y ∧ ¬ x < y + 1) ∧ ¬ (x = y ∧ ¬ x < y + 1)
    omega
  induction n with
  | zero => exact iff_of_false (e x x).1 fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨-, p, q, r⟩ := e x (val_iff_lem_8 M n)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, Nat.exists_lt_succ_right, ← ih]
    exact ⟨fun l => by_contra fun o => p ⟨l, not_or.1 o⟩, fun l => by_contra fun o => l.elim (fun l => q ⟨l, o⟩) fun l => r ⟨l, o⟩⟩
end PolynomialRingsNs1080.CoreArithmeticNs2698
