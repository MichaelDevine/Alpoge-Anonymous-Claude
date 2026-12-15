import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace Arithmetic2.MatrixLinearNs1334

structure CoreArithmeticNs226 (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  polynomial_rings_iff_lem_122 : π ≠ 0
  prop_fld_40 : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace CoreArithmeticNs226

variable (v : CoreArithmeticNs226 K)

def ArtinGaloisNs3068 (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def artin_galois_exists_lem_16 (a : K) : ℤ := max 0 (-v.ord a)

def IsCoeffEqPred12 (c : K) (l n : ℤ) (h : K[X]) : Prop := ∀ j : ℕ, v.ArtinGaloisNs3068 (n - j * l) ((taylor c h).coeff j)

def IsSubmoduleIffPred (I : Finset K) (c : K) (l : ℤ) : Finset K := I.filter fun x => v.ArtinGaloisNs3068 l (x - c)

def IsMatrixLinearNePred4 (I : Finset K) (ρ σ : ℤ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def IsTensorLiouvilleEqPred2 (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.IsSubmoduleIffPred I p.2 p.1)).filter fun E => 2 ≤ #E.2

def IsSumExistsPred80 (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop := c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.IsSubmoduleIffPred I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ := ∑ i ∈ Ioc ρ l, μ (i, v.IsSubmoduleIffPred I c i)

def submodule_abs_le_of_matrix_lem (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) := {e | ∀ a, v.ArtinGaloisNs3068 0 a → v.ArtinGaloisNs3068 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop := ∀ a : K, algebraMap K L a ∈ V ↔ v.ArtinGaloisNs3068 0 a

end CoreArithmeticNs226

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def CoreArithmeticNs226.F (v : CoreArithmeticNs226 K) (c : ℝ) (I : Finset K) : ℝ := ∑ E ∈ v.IsTensorLiouvilleEqPred2 I (-v.submodule_abs_le_of_matrix_lem I) (v.submodule_abs_le_of_matrix_lem I), wt c #I #E.2

inductive PlacedSiteTensor : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : PlacedSiteTensor 0 fun _ => a
  | lin (x : K) : PlacedSiteTensor 1 fun e => e x
  | zero (n : ℕ) : PlacedSiteTensor n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} : PlacedSiteTensor n f → PlacedSiteTensor n g → PlacedSiteTensor n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} : PlacedSiteTensor m f → PlacedSiteTensor n g → PlacedSiteTensor (m + n) fun e => f e * g e

def MatrixLinearNs1324 (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) : Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def LinIndepProdStruct : Prop := ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ MatrixLinearNs1324 k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def CoreArithmeticNs226.combinatoricsGraphDef_72 (v : CoreArithmeticNs226 K) (Z : Finset K) : ℝ := ∑ z ∈ Z, (v.artin_galois_exists_lem_16 z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : CoreArithmeticNs226 K → ℕ) (𝒱 : Set (CoreArithmeticNs226 K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.ArtinGaloisNs3068 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.ArtinGaloisNs3068 0 (a i) ∧ v.ArtinGaloisNs3068 0 (b i)) ∧ w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  sum_iff_lem_44 : ∀ (N : ℕ) (Δ : Derivation k K K → K), PlacedSiteTensor N Δ → (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η → ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧ (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.combinatoricsGraphDef_72 Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end Arithmetic2.MatrixLinearNs1334
