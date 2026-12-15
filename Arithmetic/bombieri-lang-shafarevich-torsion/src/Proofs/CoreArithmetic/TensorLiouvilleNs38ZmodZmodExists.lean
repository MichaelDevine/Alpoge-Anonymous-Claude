import Proofs.CoreArithmetic.CoreArithmeticNs1040CoreArithmeticNs1754
import Proofs.TensorLiouville.TensorLiouvilleNs38CoreArithmeticNs3170
set_option autoImplicit false

namespace CoreArithmeticNs1040.TensorLiouvilleNs38
open Classical
noncomputable section
variable {σ : Type} {MatrixLinearNs2678 : σ → Type} [∀ s, Nonempty (MatrixLinearNs2678 s)]

def IsZmodZmodExistsPred {s : σ} (a : MatrixLinearNs2678 s) : ∀ s, MatrixLinearNs2678 s := Function.update (fun _ => Classical.ofNonempty) s a
theorem core_arithmetic_eq_lem_9064 {s : σ} (a : MatrixLinearNs2678 s) : IsZmodZmodExistsPred a s = a := Function.update_self _ _ _
def IsCoreArithmeticEqPred1338 {s : σ} (F : (ℕ → ∀ s, MatrixLinearNs2678 s) → MatrixLinearNs2678 s) : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) := (fun w => IsZmodZmodExistsPred (F w), fun _ _ => True)
omit [∀ s, Nonempty (MatrixLinearNs2678 s)] in
def IsCoreArithmeticEqPred2478 {a b : σ} (r : MatrixLinearNs2678 a → MatrixLinearNs2678 b → Prop) : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) := (fun w => w 0, fun u v => r (u a) (v b))
theorem core_arithmetic_eq_lem_16908 {D : ℕ → PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s)} {c : ℕ} {s : σ} {F : (ℕ → ∀ s, MatrixLinearNs2678 s) → MatrixLinearNs2678 s} (h : D c = IsCoreArithmeticEqPred1338 F) (B) (e : ℕ) :
    val D B (polynomial_rings_eq_lem_48 c e) s = F fun i => val D B (core_arithmetic_eq_lem_62 e i) := (congrFun (tensor_liouville_eq_lem_638 h B e) s).trans (core_arithmetic_eq_lem_9064 _)
def linearRecurrenceDef_4 (M : CoreArithmeticNs1754 MatrixLinearNs2678) : ∀ Γ : List σ, (ℕ → ∀ s, M.T s) → ConvexMeasureNs1330 M Γ
  | [], _ => ()
  | s :: Γ, w => (w 0 s, linearRecurrenceDef_4 M Γ fun i => w (i + 1))
def IsCoreArithmeticEqPred6 (c : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) → ℕ) (s : σ) : ℕ := c (IsCoreArithmeticEqPred2478 fun x y : MatrixLinearNs2678 s => x = y)
def IsCoreArithmeticEqPred50 {a b s : σ} (f : MatrixLinearNs2678 a → MatrixLinearNs2678 b → MatrixLinearNs2678 s) : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) := IsCoreArithmeticEqPred1338 fun w => f (w 0 a) (w 1 b)
def IsCoreArithmeticEqPred1112 (n x y : ℕ) : ℕ := polynomial_rings_eq_lem_48 n (Nat.pair x (Nat.pair y 0))
theorem core_arithmetic_eq_lem_12428 {D : ℕ → PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s)} {c : ℕ} {a b s : σ} {f : MatrixLinearNs2678 a → MatrixLinearNs2678 b → MatrixLinearNs2678 s} (h : D c = IsCoreArithmeticEqPred50 f) (B) (x y : ℕ) :
    val D B (IsCoreArithmeticEqPred1112 c x y) s = f (val D B x a) (val D B y b) := (core_arithmetic_eq_lem_16908 h B _).trans (by simp)
def MatrixLinearNs1644 (c : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) → ℕ) (t : ℕ → Prop) : CoreArithmeticNs1754 MatrixLinearNs2678 where
  T s := Quot fun x y => t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) x y)
  ap f x y := Quot.mk _ (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x.out y.out)
  matrix_linear_le_lem_368 a := Quot.mk _ (polynomial_rings_eq_lem_48 (c (IsCoreArithmeticEqPred1338 fun _ => a)) 0)
  matrix_linear_iff_lem_120 r x y := t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x.out y.out)
def mk (c : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) → ℕ) (t : ℕ → Prop) (x : ℕ) (s : σ) : (MatrixLinearNs1644 c t).T s := Quot.mk _ x
def CoreArithmeticNs3744 (c : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) → ℕ) (t : ℕ → Prop) (Γ : List σ) (e : ℕ) : ConvexMeasureNs1330 (MatrixLinearNs1644 c t) Γ := linearRecurrenceDef_4 _ Γ fun i => mk c t (core_arithmetic_eq_lem_62 e i)
def PolynomialRingsNs1206 (D : ℕ → PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s)) (B : ∀ s, MatrixLinearNs2678 s) (Γ : List σ) (e : ℕ) : ConvexMeasureNs1330 (CoreArithmeticNs2152 MatrixLinearNs2678) Γ :=
  linearRecurrenceDef_4 (CoreArithmeticNs2152 MatrixLinearNs2678) Γ fun i => val D B (core_arithmetic_eq_lem_62 e i)
theorem core_arithmetic_eq_lem_21010 (c : PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) → ℕ) (t) (s Γ) (x e : ℕ) : CoreArithmeticNs3744 c t (s :: Γ) (Nat.pair x e) = (mk c t x s, CoreArithmeticNs3744 c t Γ e) := by
  show (mk c t (core_arithmetic_eq_lem_62 (Nat.pair x e) 0) s, CoreArithmeticNs3744 c t Γ (Nat.pair x e).unpair.2) = _
  rw [tensor_liouville_eq_lem_48, Nat.unpair_pair]
omit [∀ s, Nonempty (MatrixLinearNs2678 s)] in
theorem core_arithmetic_eq_lem_4734 (D : ℕ → PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s)) (B) (s Γ) (x e : ℕ) : PolynomialRingsNs1206 D B (s :: Γ) (Nat.pair x e) = (val D B x s, PolynomialRingsNs1206 D B Γ e) := by
  show (val D B (core_arithmetic_eq_lem_62 (Nat.pair x e) 0) s, PolynomialRingsNs1206 D B Γ (Nat.pair x e).unpair.2) = _
  rw [tensor_liouville_eq_lem_48, Nat.unpair_pair]

omit [∀ s, Nonempty (MatrixLinearNs2678 s)] in
theorem core_arithmetic_iff_lem_1066 (s : σ) : ConvexMeasureSitesNs2 (U := ∀ s, MatrixLinearNs2678 s) (fun _ _ => True) fun c D B => ∀ x y, core_arithmetic_eq_of_matrix_lem_106 D B (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) x y) ↔ val D B x s = val D B y s :=
  (ConvexMeasureSitesNs2.sym _).mono (fun _ _ h => h) fun _ _ B h => tensor_liouville_iff_lem_4 h B

theorem core_arithmetic_eq_lem_8600 {a b s : σ} (f : MatrixLinearNs2678 a → MatrixLinearNs2678 b → MatrixLinearNs2678 s) :
    ConvexMeasureSitesNs2 (fun c t => ∀ x y, (MatrixLinearNs1644 c t).ap f (mk c t x a) (mk c t y b) = mk c t (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x y) s)
      fun c D B => ∀ x y, val D B (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x y) s = f (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Primrec fun e => IsCoreArithmeticEqPred1112 n (core_arithmetic_eq_lem_62 e i) (core_arithmetic_eq_lem_62 e j) := fun n i j => tensor_liouville_eq_lem_804 n (tensor_liouville_eq_lem_806 (abs_eq_lem_1504 i) (abs_eq_lem_1504 j))
  refine ((((ConvexMeasureSitesNs2.sym (IsCoreArithmeticEqPred50 f)).core_arithmetic_eq_lem_264 ((core_arithmetic_iff_lem_1066 a).core_arithmetic_eq_lem_264 ((core_arithmetic_iff_lem_1066 b).core_arithmetic_eq_lem_264 (core_arithmetic_iff_lem_1066 s)))).matrixDef_332
    (fun c => (CoreArithmeticNs3170.tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c a) (abs_eq_lem_1504 0) (abs_eq_lem_1504 1)).core_arithmetic_eq_lem_240 (CoreArithmeticNs3170.tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) (p (c (IsCoreArithmeticEqPred50 f)) 0 2) (p (c (IsCoreArithmeticEqPred50 f)) 1 2)))
    fun c D B h e k => ?_).matrixDef_332
    (fun c => (CoreArithmeticNs3170.tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c b) (abs_eq_lem_1504 0) (abs_eq_lem_1504 1)).core_arithmetic_eq_lem_240 (CoreArithmeticNs3170.tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) (p (c (IsCoreArithmeticEqPred50 f)) 2 0) (p (c (IsCoreArithmeticEqPred50 f)) 2 1)))
    fun c D B h e k => ?_).mono (fun c t h x y => ?_) fun c D B h => core_arithmetic_eq_lem_12428 h.1 B
  · exact (h.2.2.2 _ _).2 (by rw [core_arithmetic_eq_lem_12428 h.1, core_arithmetic_eq_lem_12428 h.1, (h.2.1 _ _).1 k])
  · exact (h.2.2.2 _ _).2 (by rw [core_arithmetic_eq_lem_12428 h.1, core_arithmetic_eq_lem_12428 h.1, (h.2.2.1 _ _).1 k])
  · have h1 := tensor_liouville_eq_lem_516 (A := fun x x' y => t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c a) x x') → t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x y) (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x' y))) h.1.2
    have h2 := tensor_liouville_eq_lem_516 (A := fun y y' x => t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c b) y y') → t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x y) (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x y'))) h.2
    exact (tensor_liouville_eq_lem_128 (fun x => mk c t (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x (Quot.out (mk c t y b))) s) (fun x x' k => Quot.sound (h1 x x' _ k)) x).trans
      (tensor_liouville_eq_lem_128 (fun y => mk c t (IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 f)) x y) s) (fun y y' k => Quot.sound (h2 y y' x k)) y)

theorem core_arithmetic_iff_lem_28 {a b : σ} (r : MatrixLinearNs2678 a → MatrixLinearNs2678 b → Prop) :
    ConvexMeasureSitesNs2 (fun c t => ∀ x y, (MatrixLinearNs1644 c t).matrix_linear_iff_lem_120 r (mk c t x a) (mk c t y b) ↔ t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x y))
      fun c D B => ∀ x y, core_arithmetic_eq_of_matrix_lem_106 D B (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x y) ↔ r (val D B x a) (val D B y b) := by
  have p : ∀ n i j, CoreArithmeticNs3170 fun e t => t (tensorLiouvilleDef_108 n (core_arithmetic_eq_lem_62 e i) (core_arithmetic_eq_lem_62 e j)) := fun n i j => .tensorLiouvilleDef_108 n (abs_eq_lem_1504 i) (abs_eq_lem_1504 j)
  have q : ConvexMeasureSitesNs2 (U := ∀ s, MatrixLinearNs2678 s) (fun _ _ => True) fun c D B => ∀ x y, core_arithmetic_eq_of_matrix_lem_106 D B (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x y) ↔ r (val D B x a) (val D B y b) :=
    (ConvexMeasureSitesNs2.sym _).mono (fun _ _ h => h) fun _ _ B h => tensor_liouville_iff_lem_4 h B
  refine (((q.core_arithmetic_eq_lem_264 ((core_arithmetic_iff_lem_1066 a).core_arithmetic_eq_lem_264 (core_arithmetic_iff_lem_1066 b))).matrixDef_332
    (fun c => (p (IsCoreArithmeticEqPred6 c a) 0 1).core_arithmetic_eq_lem_240 ((p (c (IsCoreArithmeticEqPred2478 r)) 0 2).iff (p (c (IsCoreArithmeticEqPred2478 r)) 1 2))) fun c D B h e k => ?_).matrixDef_332
    (fun c => (p (IsCoreArithmeticEqPred6 c b) 0 1).core_arithmetic_eq_lem_240 ((p (c (IsCoreArithmeticEqPred2478 r)) 2 0).iff (p (c (IsCoreArithmeticEqPred2478 r)) 2 1))) fun c D B h e k => ?_).mono
    (fun c t h x y => ?_) fun c D B h => h.1
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.1 _ _).1 k]) (h.1 _ _).symm)
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.2 _ _).1 k]) (h.1 _ _).symm)
  · have h1 := tensor_liouville_eq_lem_516 (A := fun x x' y => t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c a) x x') → (t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x y) ↔ t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x' y))) h.1.2
    have h2 := tensor_liouville_eq_lem_516 (A := fun y y' x => t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c b) y y') → (t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x y) ↔ t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x y'))) h.2
    exact iff_of_eq ((tensor_liouville_eq_lem_128 (fun x => t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x (Quot.out (mk c t y b)))) (fun x x' k => propext (h1 x x' _ k)) x).trans
      (tensor_liouville_eq_lem_128 (fun y => t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) x y)) (fun y y' k => propext (h2 y y' x k)) y))

theorem core_arithmetic_iff_lem_106 (s : σ) : ConvexMeasureSitesNs2 (U := ∀ s, MatrixLinearNs2678 s) (fun c t => ∀ x y, mk c t x s = mk c t y s ↔ t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) x y))
    fun c D B => ∀ x y, core_arithmetic_eq_of_matrix_lem_106 D B (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) x y) ↔ val D B x s = val D B y s :=
  ((core_arithmetic_iff_lem_28 fun x y : MatrixLinearNs2678 s => x = y).matrixDef_332 (fun c => CoreArithmeticNs3170.tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) .id .id) fun _ _ _ h _ => (h _ _).2 rfl).mono
    (fun _ _ h x y => ⟨fun e => (h.1 x y).1 (by rw [e]; exact (h.1 y y).2 (h.2 y)), fun k => Quot.sound k⟩) fun _ _ _ h => h

theorem core_arithmetic_exists_lem_220 {s : σ} (a : MatrixLinearNs2678 s) : ConvexMeasureSitesNs2 (U := ∀ s, MatrixLinearNs2678 s) (fun _ _ => True) fun c D B => val D B (polynomial_rings_eq_lem_48 (c (IsCoreArithmeticEqPred1338 fun _ => a)) 0) s = a :=
  (ConvexMeasureSitesNs2.sym _).mono (fun _ _ h => h) fun _ _ B h => core_arithmetic_eq_lem_16908 h B 0

theorem core_arithmetic_eq_lem_24096 {Γ : List σ} {s : σ} {τ : ∀ M : CoreArithmeticNs1754 MatrixLinearNs2678, ConvexMeasureNs1330 M Γ → M.T s} (h : WittSubspaceNs282 Γ s τ) : ∃ f : (PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) → ℕ) → ℕ → ℕ,
    (∀ c, Primrec (f c)) ∧ ConvexMeasureSitesNs2 (fun c t => ∀ e, τ (MatrixLinearNs1644 c t) (CoreArithmeticNs3744 c t Γ e) = mk c t (f c e) s)
      fun c D B => ∀ e, τ (CoreArithmeticNs2152 MatrixLinearNs2678) (PolynomialRingsNs1206 D B Γ e) = val D B (f c e) s := by
  induction h with
  | hd Γ s => exact ⟨fun _ e => core_arithmetic_eq_lem_62 e 0, fun _ => abs_eq_lem_1504 0, .triv (fun _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  | IsMatrixLinearExistsPred212 s' _ ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨fun c e => f c e.unpair.2, fun c => (a c).comp tensor_liouville_eq_lem_802,
      b.mono (fun _ _ h e => h e.unpair.2) fun _ _ _ h e => h e.unpair.2⟩
  | matrix_linear_le_lem_368 Γ s a => exact ⟨fun c _ => polynomial_rings_eq_lem_48 (c (IsCoreArithmeticEqPred1338 fun _ => a)) 0, fun _ => .const _,
      (core_arithmetic_exists_lem_220 a).mono (fun _ _ _ _ => rfl) fun _ _ _ h _ => h.symm⟩
  | ap g _ _ ih ih' =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := ih'
    exact ⟨fun c e => IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 g)) (f c e) (f' c e), fun c => tensor_liouville_eq_lem_804 _ (tensor_liouville_eq_lem_806 (a c) (a' c)),
      ((b.core_arithmetic_eq_lem_264 b').core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_8600 g)).mono (fun c t h e => (congrArg₂ ((MatrixLinearNs1644 c t).ap g) (h.1.1 e) (h.1.2 e)).trans (h.2 _ _))
        fun _ _ _ h e => (congrArg₂ g (h.1.1 e) (h.1.2 e)).trans (h.2 _ _).symm⟩

theorem core_arithmetic_iff_lem_326 {Γ : List σ} {φ : ∀ M : CoreArithmeticNs1754 MatrixLinearNs2678, ConvexMeasureNs1330 M Γ → Prop} (h : PolynomialRingsNs1076 Γ φ) : ∃ P : (PolynomialRingsNs2078 (∀ s, MatrixLinearNs2678 s) → ℕ) → ℕ → (ℕ → Prop) → Prop,
    (∀ c, CoreArithmeticNs3170 (P c)) ∧ ConvexMeasureSitesNs2 (fun c t => ∀ e, φ (MatrixLinearNs1644 c t) (CoreArithmeticNs3744 c t Γ e) ↔ P c e t)
      fun c D B => ∀ e, φ (CoreArithmeticNs2152 MatrixLinearNs2678) (PolynomialRingsNs1206 D B Γ e) ↔ P c e (core_arithmetic_eq_of_matrix_lem_106 D B) := by
  induction h with
  | @eq Γ s _ _ h h' =>
    obtain ⟨f, a, b⟩ := core_arithmetic_eq_lem_24096 h
    obtain ⟨f', a', b'⟩ := core_arithmetic_eq_lem_24096 h'
    exact ⟨fun c e t => t (tensorLiouvilleDef_108 (IsCoreArithmeticEqPred6 c s) (f c e) (f' c e)), fun c => .tensorLiouvilleDef_108 _ (a c) (a' c),
      ((b.core_arithmetic_eq_lem_264 b').core_arithmetic_eq_lem_264 (core_arithmetic_iff_lem_106 s)).mono (fun c t h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | matrix_linear_iff_lem_120 r h h' =>
    obtain ⟨f, a, b⟩ := core_arithmetic_eq_lem_24096 h
    obtain ⟨f', a', b'⟩ := core_arithmetic_eq_lem_24096 h'
    exact ⟨fun c e t => t (tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 r)) (f c e) (f' c e)), fun c => .tensorLiouvilleDef_108 _ (a c) (a' c),
      ((b.core_arithmetic_eq_lem_264 b').core_arithmetic_eq_lem_264 (core_arithmetic_iff_lem_28 r)).mono
        (fun c t h e => (iff_of_eq (congrArg₂ ((MatrixLinearNs1644 c t).matrix_linear_iff_lem_120 r) (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ r (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | not _ ih =>
    obtain ⟨P, a, b⟩ := ih
    exact ⟨fun c e t => ¬ P c e t, fun c => (a c).core_arithmetic_eq_lem_174, b.mono (fun _ _ h e => not_congr (h e)) fun _ _ _ h e => not_congr (h e)⟩
  | and _ _ ih ih' =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨P', a', b'⟩ := ih'
    exact ⟨fun c e t => P c e t ∧ P' c e t, fun c => (a c).core_arithmetic_eq_lem_264 (a' c),
      (b.core_arithmetic_eq_lem_264 b').mono (fun _ _ h e => and_congr (h.1 e) (h.2 e)) fun _ _ _ h e => and_congr (h.1 e) (h.2 e)⟩
  | @all Γ s φ _ ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨F, hF⟩ : ∃ F : (ℕ → ∀ s, MatrixLinearNs2678 s) → MatrixLinearNs2678 s, ∀ w, φ (CoreArithmeticNs2152 MatrixLinearNs2678) (F w, linearRecurrenceDef_4 (CoreArithmeticNs2152 MatrixLinearNs2678) Γ w) → ∀ x : MatrixLinearNs2678 s, φ (CoreArithmeticNs2152 MatrixLinearNs2678) (x, linearRecurrenceDef_4 (CoreArithmeticNs2152 MatrixLinearNs2678) Γ w) :=
      ⟨fun w => epsilon fun x : MatrixLinearNs2678 s => ¬ φ (CoreArithmeticNs2152 MatrixLinearNs2678) (x, linearRecurrenceDef_4 (CoreArithmeticNs2152 MatrixLinearNs2678) Γ w), fun w h x => by_contra fun n =>
        epsilon_spec (p := fun x : MatrixLinearNs2678 s => ¬ φ (CoreArithmeticNs2152 MatrixLinearNs2678) (x, linearRecurrenceDef_4 (CoreArithmeticNs2152 MatrixLinearNs2678) Γ w)) ⟨x, n⟩ h⟩
    have g : ∀ c, CoreArithmeticNs3170 fun e t => P c (Nat.pair (polynomial_rings_eq_lem_48 (c (IsCoreArithmeticEqPred1338 F)) e) e) t := fun c =>
      (a c).comp (Primrec₂.natPair.comp (tensor_liouville_eq_lem_804 _ .id) .id)
    have k : ∀ c D B, ((∀ e, φ (CoreArithmeticNs2152 MatrixLinearNs2678) (PolynomialRingsNs1206 D B (s :: Γ) e) ↔ P c e (core_arithmetic_eq_of_matrix_lem_106 D B)) ∧ D (c (IsCoreArithmeticEqPred1338 F)) = IsCoreArithmeticEqPred1338 F) →
        ∀ e, (∀ x : MatrixLinearNs2678 s, φ (CoreArithmeticNs2152 MatrixLinearNs2678) (x, PolynomialRingsNs1206 D B Γ e)) ↔ P c (Nat.pair (polynomial_rings_eq_lem_48 (c (IsCoreArithmeticEqPred1338 F)) e) e) (core_arithmetic_eq_of_matrix_lem_106 D B) := fun c D B h e => by
      rw [← h.1, core_arithmetic_eq_lem_4734, core_arithmetic_eq_lem_16908 h.2]
      exact ⟨fun h => h _, hF _⟩
    refine ⟨_, g, ((b.core_arithmetic_eq_lem_264 (ConvexMeasureSitesNs2.sym (IsCoreArithmeticEqPred1338 F))).matrixDef_332 (fun c => ((g c).comp tensor_liouville_eq_lem_802).core_arithmetic_eq_lem_240 (a c))
      fun c D B h e m => (h.1 e).1 ((k c D B h _).2 m _)).mono (fun c t h e => ⟨fun m => (h.1.1 _).1 ?_, fun m x => ?_⟩) k⟩
    · rw [core_arithmetic_eq_lem_21010]; exact m _
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      have := (h.1.1 _).2 (h.2 (Nat.pair x e) (by rw [Nat.unpair_pair]; exact m))
      rw [core_arithmetic_eq_lem_21010] at this
      exact this
end
end CoreArithmeticNs1040.TensorLiouvilleNs38

namespace CoreArithmeticNs1040
open TensorLiouvilleNs38
theorem core_arithmetic_eq_lem_22782 : ComputableStruct12 := by
  rintro σ MatrixLinearNs2678 _ n z sc lt schemes_curves_prop_lem_1272 ⟨φ, hφ, h0, H⟩
  obtain ⟨P, a, b⟩ := core_arithmetic_iff_lem_326 hφ
  obtain ⟨c, D, A, g, h1, h2⟩ := ((b.core_arithmetic_eq_lem_264 ((core_arithmetic_eq_lem_8600 sc).core_arithmetic_eq_lem_264 (core_arithmetic_exists_lem_220 z))).core_arithmetic_eq_lem_264 ((core_arithmetic_iff_lem_28 lt).core_arithmetic_eq_lem_264 (core_arithmetic_iff_lem_28 schemes_curves_prop_lem_1272))).core_arithmetic_eq_zero_lem_8
  let nm : ℕ → ℕ := fun k => (fun x => IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 sc)) x x)^[k] (polynomial_rings_eq_lem_48 (c (IsCoreArithmeticEqPred1338 fun _ => z)) 0)
  have suppCoeffSumDef_2 : Primrec nm := Primrec.nat_iterate (h := fun (_ : ℕ) x => IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 sc)) x x) .id (.const _)
    ((tensor_liouville_eq_lem_804 _ (tensor_liouville_eq_lem_806 .id .id)).comp .snd)
  obtain ⟨G, hG, h⟩ := (((g.comp tensor_liouville_eq_lem_802).core_arithmetic_eq_lem_264 ((a c).comp (.const 0))).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3170.tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 lt)) (suppCoeffSumDef_2.comp tensor_liouville_eq_lem_802) (.const 0)).core_arithmetic_eq_lem_264
    (CoreArithmeticNs3170.tensorLiouvilleDef_108 (c (IsCoreArithmeticEqPred2478 schemes_curves_prop_lem_1272)) (suppCoeffSumDef_2.comp (abs_eq_lem_1504 0)) (.const 0)))).coreArithmeticDef_52 fun k t => by
      by_contra coeff_ne_zero_of_val_lem
      simp only [not_exists, not_not, Nat.unpair_pair, tensor_liouville_eq_lem_48] at coeff_ne_zero_of_val_lem
      obtain ⟨⟨r1, r2, -⟩, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := h1 t fun e => (coeff_ne_zero_of_val_lem e).1.1
      have e : ∀ j, (MatrixLinearNs1644 c t).abelian_heights_le_lem_14 z sc j = mk c t (nm j) n := fun j =>
        ((show Function.Semiconj (fun x => mk c t x n) (fun x => IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 sc)) x x) fun x => (MatrixLinearNs1644 c t).ap sc x x from
          fun x => (r2 x x).symm).iterate_right j _).symm
      refine H (MatrixLinearNs1644 c t) ((r1 0).2 (coeff_ne_zero_of_val_lem 0).1.2) k (mk c t 0 n) (fun j => ?_) ?_
      · rw [e]; exact (matrix_linear_le_lem_238 _ _).2 (coeff_ne_zero_of_val_lem j).2.1
      · rw [e]; exact (matrix_linear_le_lem_1950 _ _).2 (coeff_ne_zero_of_val_lem 0).2.2
  refine ⟨G, hG, fun k B hB hb => ?_⟩
  obtain ⟨j, hj, hn⟩ := h k (core_arithmetic_eq_of_matrix_lem_106 D (IsZmodZmodExistsPred B))
  obtain ⟨abelianHeightsDef_526, ⟨r1, r2, val_fld_864⟩, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := h2 (IsZmodZmodExistsPred B)
  have e : ∀ j, val D (IsZmodZmodExistsPred B) (nm j) n = (CoreArithmeticNs2152 MatrixLinearNs2678).abelian_heights_le_lem_14 z sc j := fun j =>
    ((show Function.Semiconj (fun x => val D (IsZmodZmodExistsPred B) x n) (fun x => IsCoreArithmeticEqPred1112 (c (IsCoreArithmeticEqPred50 sc)) x x) fun x => sc x x from
      fun x => r2 x x).iterate_right j _).trans (congrArg (fun x => sc x x)^[j] val_fld_864)
  simp only [Nat.unpair_pair, tensor_liouville_eq_lem_48] at hn
  refine hn ⟨⟨abelianHeightsDef_526 j, (r1 0).1 h0⟩, (matrix_linear_le_lem_238 _ _).2 ?_, (matrix_linear_le_lem_1950 _ _).2 ?_⟩
  · rw [e, artin_galois_eq_zero_lem_6, core_arithmetic_eq_lem_9064]; exact hB j hj
  · rw [e, artin_galois_eq_zero_lem_6, core_arithmetic_eq_lem_9064]; exact hb
end CoreArithmeticNs1040
