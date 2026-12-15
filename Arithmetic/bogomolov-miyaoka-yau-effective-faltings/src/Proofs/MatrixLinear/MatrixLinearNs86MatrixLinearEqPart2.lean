import Mathlib

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

variable {k A V B ι : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] {r : ℕ}

def IsMatrixLinearEqPred2022 (E : A →ₗ[k] V) : Prop := Module.Finite k (LinearMap.range E)

def matrixLinearDef_904 (E : End k A) : k :=
  LinearMap.trace k (LinearMap.range E) (E.restrict fun x _ => LinearMap.mem_range_self E x)

def IsMatrixLinearEqPred994 (p : A →ₗ[k] V) (s : V →ₗ[k] A) : Prop := IsMatrixLinearEqPred2022 (.id - s ∘ₗ p) ∧ IsMatrixLinearEqPred2022 (.id - p ∘ₗ s)

def matrixLinearDef_1120 (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T : End k A) (U : End k V) : k :=
  matrixLinearDef_904 ((.id - s ∘ₗ p) ∘ₗ T) + matrixLinearDef_904 (p ∘ₗ T ∘ₗ s - U)

def matrix_linear_eq_lem_8260 (j : ℕ) : ℤ := -((j : ℤ) + 1)

def matrixLinearDef_210 (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

variable (k A B) in
structure WittSubspaceNs1120 where
  c : B → ℤ → A →ₗ[k] k
  t : B → ℤ → A
  fin : ∀ f, (Function.support fun x : B × ℕ => c x.1 (matrix_linear_eq_lem_8260 x.2) f).Finite
  dual : ∀ β i j, c β i (t β j) = if i = j then 1 else 0

namespace WittSubspaceNs1120
variable (Y : WittSubspaceNs1120 k A B)

def matrix_linear_eq_of_mvpoly_poly_lem_274 : A →ₗ[k] B × ℕ →₀ k where
  toFun f := .ofSupportFinite _ (Y.fin f)
  map_add' f g := by ext x; simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by ext x; simp [Finsupp.ofSupportFinite_coe]

theorem matrix_linear_eq_lem_8884 (f : A) (x : B × ℕ) : Y.matrix_linear_eq_of_mvpoly_poly_lem_274 f x = Y.c x.1 (matrix_linear_eq_lem_8260 x.2) f := rfl

def G (β : B) (i : ℤ) (f : A) : Prop := ∀ l < i, Y.c β l f = 0

def m (T : End k A) (β : B) (j l : ℤ) : k := Y.c β j (T (Y.t β l))

def core_arithmetic_eq_lem_17920 (T : End k A) : End k (B × ℕ →₀ k) :=
  Finsupp.linearCombination k fun x => (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (T (Y.t x.1 (matrix_linear_eq_lem_8260 x.2)))).filter fun y => y.1 = x.1

def tau_2 (s : (B × ℕ →₀ k) →ₗ[k] A) (T : End k A) : k := matrixLinearDef_1120 Y.matrix_linear_eq_of_mvpoly_poly_lem_274 s T (Y.core_arithmetic_eq_lem_17920 T)

def CoreArithmeticNs2290 (T : End k A) (D : Finset B) (N : ℕ) : Prop :=
  (∀ β i f, Y.G β i f → Y.G β (i - N) (T f)) ∧ ∀ β ∉ D, ∀ f, Y.G β 0 f → Y.G β 0 (T f)

structure LinearRecurrenceSymbolsNs (n : ℤ) (T : End k A) (α : B → ℤ → k) : Prop where
  zmod_eq_of_measurable_lem_2 : ∃ D N, Y.CoreArithmeticNs2290 T D N
  entry : ∀ β j l, Y.m T β j l = α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k)
  fin : (Function.support fun x : B × ℕ => α x.1 (matrix_linear_eq_lem_8260 x.2)).Finite

structure ArtinGaloisNs760 (n : ℤ) (CombinatoricsGraphNs1088 : Finset B) (Γ : Submodule k A) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A)
    (q : Fin r → A) : Prop where
  pos : 1 ≤ n
  inj : Set.InjOn π D
  off : ∀ x ∈ D, π x ∉ CombinatoricsGraphNs1088
  low : ∀ f, (∀ β ∈ CombinatoricsGraphNs1088, Y.G β (1 - n) f) → f ∈ Γ
  up : ∀ f ∈ Γ, ∀ β ∈ CombinatoricsGraphNs1088, Y.G β (-n) f
  free : LinearIndependent k q
  span : ∀ f, f ∈ Submodule.span k (Set.range q) ↔ f ∈ Γ ∧ ∀ β ∉ CombinatoricsGraphNs1088, Y.G β 0 f
  pole : ∀ x ∈ D, ∀ j, e x j ∈ Γ ∧ ∀ β ∉ CombinatoricsGraphNs1088, ∀ i, Y.c β (matrix_linear_eq_lem_8260 i) (e x j) = if β = π x ∧ i = j then 1 else 0
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.matrix_linear_eq_of_mvpoly_poly_lem_274 f y = v y

end WittSubspaceNs1120

def IsAbsPropPred42 (α α' : B → ℤ → k) : k := ∑ᶠ x : B × ℕ,
  ((x.2 : k) ^ 3 - x.2) * (α x.1 (1 - x.2) * α' x.1 (1 + x.2) - α' x.1 (1 - x.2) * α x.1 (1 + x.2))

def IsMatrixLinearPropPred88 (c : ι → ℤ → A → k) (T : A → A) (n : ℤ) (a : ι → k) (D : Finset ι) (N : ℕ) (e : ι → ℕ → A)
    (q : Fin r → A) (τ : k) : Prop := ∃ m : Matrix (Fin r) (Fin r) k,
  (∀ i, T (q i) = ∑ j, m i j • q j + ∑ x ∈ D, ∑ j ∈ Finset.range N, c x (matrix_linear_eq_lem_8260 j) (T (q i)) • e x j) ∧
    τ = m.trace + ∑ x ∈ D, ∑ j ∈ Finset.range N, (c x (matrix_linear_eq_lem_8260 j) (T (e x j)) - a x * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k))

def IsSubmodulePropPred (k : Type) {A : Type} [Field k] [AddCommGroup A] [Module k A] {r : ℕ} (q : Fin r → A)
    (W : Submodule k A) : Prop := LinearIndependent k q ∧ Submodule.span k (Set.range q) = W

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
