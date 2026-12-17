import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace aux_sym_5167.AuxNs3358

structure aux_sym_360 (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  aux_sym_2549 : π ≠ 0
  fld_52 : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace aux_sym_360

variable (v : aux_sym_360 K)

def aux_sym_10637 (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def aux_sym_308 (a : K) : ℤ := max 0 (-v.ord a)

def polyCoeffDef_52 (c : K) (l n : ℤ) (h : K[X]) : Prop := ∀ j : ℕ, v.aux_sym_10637 (n - j * l) ((taylor c h).coeff j)

def aux_sym_205 (I : Finset K) (c : K) (l : ℤ) : Finset K := I.filter fun x => v.aux_sym_10637 l (x - c)

def aux_sym_2776 (I : Finset K) (ρ σ : ℤ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def auxDef_167 (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.aux_sym_205 I p.2 p.1)).filter fun E => 2 ≤ #E.2

def auxDef_8210 (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop := c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.aux_sym_205 I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ := ∑ i ∈ Ioc ρ l, μ (i, v.aux_sym_205 I c i)

def aux_decl_369 (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) := {e | ∀ a, v.aux_sym_10637 0 a → v.aux_sym_10637 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop := ∀ a : K, algebraMap K L a ∈ V ↔ v.aux_sym_10637 0 a

end aux_sym_360

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def aux_sym_360.F (v : aux_sym_360 K) (c : ℝ) (I : Finset K) : ℝ := ∑ E ∈ v.auxDef_167 I (-v.aux_decl_369 I) (v.aux_decl_369 I), wt c #I #E.2

inductive aux_decl_822 : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : aux_decl_822 0 fun _ => a
  | lin (x : K) : aux_decl_822 1 fun e => e x
  | zero (n : ℕ) : aux_decl_822 n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} : aux_decl_822 n f → aux_decl_822 n g → aux_decl_822 n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} : aux_decl_822 m f → aux_decl_822 n g → aux_decl_822 (m + n) fun e => f e * g e

def aux_sym_5128 (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) : Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def intermediateFieldLinIndepAlgHomDef : Prop := ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ aux_sym_5128 k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def aux_sym_360.aux_sym_889 (v : aux_sym_360 K) (Z : Finset K) : ℝ := ∑ z ∈ Z, (v.aux_sym_308 z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : aux_sym_360 K → ℕ) (𝒱 : Set (aux_sym_360 K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.aux_sym_10637 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.aux_sym_10637 0 (a i) ∧ v.aux_sym_10637 0 (b i)) ∧ w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  aux_sym_4751 : ∀ (N : ℕ) (Δ : Derivation k K K → K), aux_decl_822 N Δ → (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η → ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧ (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.aux_sym_889 Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end aux_sym_5167.AuxNs3358
