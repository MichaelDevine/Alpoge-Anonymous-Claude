import Mathlib

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

variable {k A V B ι : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] {r : ℕ}

def linearMapDef_128 (E : A →ₗ[k] V) : Prop := Module.Finite k (LinearMap.range E)

def traceLinearMapDef_2 (E : End k A) : k :=
  LinearMap.trace k (LinearMap.range E) (E.restrict fun x _ => LinearMap.mem_range_self E x)

def linearMapDef_69 (p : A →ₗ[k] V) (s : V →ₗ[k] A) : Prop := linearMapDef_128 (.id - s ∘ₗ p) ∧ linearMapDef_128 (.id - p ∘ₗ s)

def aux_decl_834 (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T : End k A) (U : End k V) : k :=
  traceLinearMapDef_2 ((.id - s ∘ₗ p) ∘ₗ T) + traceLinearMapDef_2 (p ∘ₗ T ∘ₗ s - U)

def aux_sym_6568 (j : ℕ) : ℤ := -((j : ℤ) + 1)

def auxDef_1844 (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

variable (k A B) in
structure aux_sym_10109 where
  c : B → ℤ → A →ₗ[k] k
  t : B → ℤ → A
  fin : ∀ f, (Function.support fun x : B × ℕ => c x.1 (aux_sym_6568 x.2) f).Finite
  dual : ∀ β i j, c β i (t β j) = if i = j then 1 else 0

namespace aux_sym_10109
variable (Y : aux_sym_10109 k A B)

def aux_sym_5331 : A →ₗ[k] B × ℕ →₀ k where
  toFun f := .ofSupportFinite _ (Y.fin f)
  map_add' f g := by ext x; simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by ext x; simp [Finsupp.ofSupportFinite_coe]

theorem aux_eq_lem_10422 (f : A) (x : B × ℕ) : Y.aux_sym_5331 f x = Y.c x.1 (aux_sym_6568 x.2) f := rfl

def G (β : B) (i : ℤ) (f : A) : Prop := ∀ l < i, Y.c β l f = 0

def m (T : End k A) (β : B) (j l : ℤ) : k := Y.c β j (T (Y.t β l))

def aux_sym_7739 (T : End k A) : End k (B × ℕ →₀ k) :=
  Finsupp.linearCombination k fun x => (Y.aux_sym_5331 (T (Y.t x.1 (aux_sym_6568 x.2)))).filter fun y => y.1 = x.1

def aux_sym_358 (s : (B × ℕ →₀ k) →ₗ[k] A) (T : End k A) : k := aux_decl_834 Y.aux_sym_5331 s T (Y.aux_sym_7739 T)

def AuxNs3906 (T : End k A) (D : Finset B) (N : ℕ) : Prop :=
  (∀ β i f, Y.G β i f → Y.G β (i - N) (T f)) ∧ ∀ β ∉ D, ∀ f, Y.G β 0 f → Y.G β 0 (T f)

structure AuxNs323 (n : ℤ) (T : End k A) (α : B → ℤ → k) : Prop where
  aux_sym_2265 : ∃ D N, Y.AuxNs3906 T D N
  entry : ∀ β j l, Y.m T β j l = α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k)
  fin : (Function.support fun x : B × ℕ => α x.1 (aux_sym_6568 x.2)).Finite

structure AuxNs1830 (n : ℤ) (aux_sym_10849 : Finset B) (Γ : Submodule k A) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A)
    (q : Fin r → A) : Prop where
  pos : 1 ≤ n
  inj : Set.InjOn π D
  off : ∀ x ∈ D, π x ∉ aux_sym_10849
  low : ∀ f, (∀ β ∈ aux_sym_10849, Y.G β (1 - n) f) → f ∈ Γ
  up : ∀ f ∈ Γ, ∀ β ∈ aux_sym_10849, Y.G β (-n) f
  free : LinearIndependent k q
  span : ∀ f, f ∈ Submodule.span k (Set.range q) ↔ f ∈ Γ ∧ ∀ β ∉ aux_sym_10849, Y.G β 0 f
  pole : ∀ x ∈ D, ∀ j, e x j ∈ Γ ∧ ∀ β ∉ aux_sym_10849, ∀ i, Y.c β (aux_sym_6568 i) (e x j) = if β = π x ∧ i = j then 1 else 0
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.aux_sym_5331 f y = v y

end aux_sym_10109

def aux_sym_7843 (α α' : B → ℤ → k) : k := ∑ᶠ x : B × ℕ,
  ((x.2 : k) ^ 3 - x.2) * (α x.1 (1 - x.2) * α' x.1 (1 + x.2) - α' x.1 (1 - x.2) * α x.1 (1 + x.2))

def matrixTraceFinsetDef (c : ι → ℤ → A → k) (T : A → A) (n : ℤ) (a : ι → k) (D : Finset ι) (N : ℕ) (e : ι → ℕ → A)
    (q : Fin r → A) (τ : k) : Prop := ∃ m : Matrix (Fin r) (Fin r) k,
  (∀ i, T (q i) = ∑ j, m i j • q j + ∑ x ∈ D, ∑ j ∈ Finset.range N, c x (aux_sym_6568 j) (T (q i)) • e x j) ∧
    τ = m.trace + ∑ x ∈ D, ∑ j ∈ Finset.range N, (c x (aux_sym_6568 j) (T (e x j)) - a x * ((aux_sym_6568 j + n : ℤ) : k))

def submoduleLinIndepDef (k : Type) {A : Type} [Field k] [AddCommGroup A] [Module k A] {r : ℕ} (q : Fin r → A)
    (W : Submodule k A) : Prop := LinearIndependent k q ∧ Submodule.span k (Set.range q) = W

end aux_sym_5167.AuxNs6291.AuxNs253
