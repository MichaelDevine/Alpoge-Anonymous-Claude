import Mathlib
set_option autoImplicit false

namespace CoreArithmeticNs1040
variable {σ : Type} (MatrixLinearNs2678 : σ → Type)
structure CoreArithmeticNs1754 : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (MatrixLinearNs2678 a → MatrixLinearNs2678 b → MatrixLinearNs2678 c) → T a → T b → T c
  matrix_linear_le_lem_368 : ∀ {a : σ}, MatrixLinearNs2678 a → T a
  matrix_linear_iff_lem_120 : ∀ {a b : σ}, (MatrixLinearNs2678 a → MatrixLinearNs2678 b → Prop) → T a → T b → Prop
def CoreArithmeticNs2152 : CoreArithmeticNs1754 MatrixLinearNs2678 := ⟨MatrixLinearNs2678, fun f => f, fun c => c, fun r => r⟩
variable {MatrixLinearNs2678}
def ConvexMeasureNs1330 (M : CoreArithmeticNs1754 MatrixLinearNs2678) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × ConvexMeasureNs1330 M Γ
inductive WittSubspaceNs282 : (Γ : List σ) → (s : σ) → (∀ M : CoreArithmeticNs1754 MatrixLinearNs2678, ConvexMeasureNs1330 M Γ → M.T s) → Prop
  | hd (Γ s) : WittSubspaceNs282 (s :: Γ) s fun _ e => e.1
  | IsMatrixLinearExistsPred212 {Γ s t} (s') : WittSubspaceNs282 Γ s t → WittSubspaceNs282 (s' :: Γ) s fun M e => t M e.2
  | matrix_linear_le_lem_368 (Γ s) (c : MatrixLinearNs2678 s) : WittSubspaceNs282 Γ s fun M _ => M.matrix_linear_le_lem_368 c
  | ap {Γ a b c t u} (f : MatrixLinearNs2678 a → MatrixLinearNs2678 b → MatrixLinearNs2678 c) : WittSubspaceNs282 Γ a t → WittSubspaceNs282 Γ b u → WittSubspaceNs282 Γ c fun M e => M.ap f (t M e) (u M e)
inductive PolynomialRingsNs1076 : (Γ : List σ) → (∀ M : CoreArithmeticNs1754 MatrixLinearNs2678, ConvexMeasureNs1330 M Γ → Prop) → Prop
  | eq {Γ s t u} : WittSubspaceNs282 Γ s t → WittSubspaceNs282 Γ s u → PolynomialRingsNs1076 Γ fun M e => t M e = u M e
  | matrix_linear_iff_lem_120 {Γ a b t u} (r : MatrixLinearNs2678 a → MatrixLinearNs2678 b → Prop) : WittSubspaceNs282 Γ a t → WittSubspaceNs282 Γ b u → PolynomialRingsNs1076 Γ fun M e => M.matrix_linear_iff_lem_120 r (t M e) (u M e)
  | not {Γ φ} : PolynomialRingsNs1076 Γ φ → PolynomialRingsNs1076 Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : PolynomialRingsNs1076 Γ φ → PolynomialRingsNs1076 Γ ψ → PolynomialRingsNs1076 Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : PolynomialRingsNs1076 (s :: Γ) φ → PolynomialRingsNs1076 Γ fun M e => ∀ x : M.T s, φ M (x, e)
def PolynomialRingsNs1928 (P : CoreArithmeticNs1754 MatrixLinearNs2678 → Prop) : Prop := ∃ φ, PolynomialRingsNs1076 [] φ ∧ φ (CoreArithmeticNs2152 MatrixLinearNs2678) () ∧ ∀ M, φ M () → P M
theorem PolynomialRingsNs1928.core_arithmetic_eq_lem_264 {P Q : CoreArithmeticNs1754 MatrixLinearNs2678 → Prop} : PolynomialRingsNs1928 P → PolynomialRingsNs1928 Q → PolynomialRingsNs1928 fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem PolynomialRingsNs1928.mono {P Q : CoreArithmeticNs1754 MatrixLinearNs2678 → Prop} (h : PolynomialRingsNs1928 P) (i : ∀ M, P M → Q M) : PolynomialRingsNs1928 Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def CoreArithmeticNs1754.abelian_heights_le_lem_14 (M : CoreArithmeticNs1754 MatrixLinearNs2678) {n : σ} (z : MatrixLinearNs2678 n) (sc : MatrixLinearNs2678 n → MatrixLinearNs2678 n → MatrixLinearNs2678 n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.matrix_linear_le_lem_368 z)
def ComputableStruct12 : Prop := ∀ (σ : Type) (MatrixLinearNs2678 : σ → Type) [∀ s, Nonempty (MatrixLinearNs2678 s)] (n : σ) (z : MatrixLinearNs2678 n) (sc : MatrixLinearNs2678 n → MatrixLinearNs2678 n → MatrixLinearNs2678 n)
  (lt schemes_curves_prop_lem_1272 : MatrixLinearNs2678 n → MatrixLinearNs2678 n → Prop), (PolynomialRingsNs1928 fun M : CoreArithmeticNs1754 MatrixLinearNs2678 => ∀ k B, (∀ j, M.matrix_linear_iff_lem_120 lt (M.abelian_heights_le_lem_14 z sc j) B) → ¬ M.matrix_linear_iff_lem_120 schemes_curves_prop_lem_1272 (M.abelian_heights_le_lem_14 z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((CoreArithmeticNs2152 MatrixLinearNs2678).abelian_heights_le_lem_14 z sc j) B) → ¬ schemes_curves_prop_lem_1272 ((CoreArithmeticNs2152 MatrixLinearNs2678).abelian_heights_le_lem_14 z sc k) B

end CoreArithmeticNs1040
