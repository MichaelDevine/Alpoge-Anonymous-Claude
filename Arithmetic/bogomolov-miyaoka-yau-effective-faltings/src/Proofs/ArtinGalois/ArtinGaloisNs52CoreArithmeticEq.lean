import Proofs.ArtinGalois.ArtinGaloisNs214Size
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisStruct524

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module
open scoped NNReal

def core_arithmetic_eq_lem_154 {ι M : Type} [Field M] (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) : ℝ :=
  Real.log (size (fun i => v (a i)) s)

section
variable (F : Type) {M : Type} [Field F] [Field M] [Algebra F M]

def ArtinGaloisNs356 (v : Valuation M ℝ≥0) : Prop := ∀ c, c ≠ 0 → v (algebraMap F M c) = 1

def PolynomialRingsNs2238 (φ : Valuation M ℝ≥0 → ℝ) : Set M := {f | ∀ v, ArtinGaloisNs356 F v → (v f : ℝ) ≤ Real.exp (φ v)}

def EffectiveForm : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ f, f ≠ 0 ∧ f ∈ PolynomialRingsNs2238 F φ}

def ConvexMeasureNs74 (S : Set M) (d : ℕ) : Prop := ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ LinearIndependent F f

def MatrixLinearNs2846 (S : Set M) (d : ℕ) : Prop := ∀ e, ConvexMeasureNs74 F S e → e ≤ d

def MatrixLinearNs2662 (A : Finset M) : Prop := Algebra.IsAlgebraic (adjoin F (A : Set M)) M

def Cone : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ A, MatrixLinearNs2662 F A ∧ core_arithmetic_eq_lem_154 id A = φ}

structure AlgClosureLoc10 {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  fin : FiniteDimensional (adjoin F (Set.range x)) M

structure GeneralPosition {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  top : adjoin F (Set.range x) = ⊤

def ArtinGaloisStruct470 (η : Finset M → ℝ) : Prop := ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (_ : Algebra L Ω) (t : Ω)
  (i : M →+* Ω), CoreArithmeticValuesNs L t ∧ (∀ c, ∃ l, i (algebraMap F M c) = algebraMap L Ω l) ∧ η = ht L t i

def deg_ne_lem {σ : Type} (x : σ → M) : ℕ := finrank (adjoin F (Set.range x)) M

def IsMvpolyPolySumExistsPred26 (m : ℕ) (X : Finset M) : Prop := ∀ φ d, ConvexMeasureNs74 F (PolynomialRingsNs2238 F φ) d → ∀ p₀ : ℕ, ∃ p ≥ p₀,
  ConvexMeasureNs74 F (PolynomialRingsNs2238 F (p • (φ + core_arithmetic_eq_lem_154 id X))) (d * p ^ m)

structure IsLinIndepSubmoduleMatrixExistsPred4 {r : ℕ} (I : (Fin (r + 1) → Finset M) → ℕ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, MatrixLinearNs2662 F (A j)) → 0 < I A
  polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ A : Fin r → Finset M, (∀ j, MatrixLinearNs2662 F (A j)) → ∃ (η : Finset M → ℝ) (γ : ℝ), ArtinGaloisStruct470 F η ∧ 0 < γ ∧
    ∀ B, MatrixLinearNs2662 F B → (I (Fin.cons B A) : ℝ) = γ * η B
  upper : ∀ A, MatrixLinearNs2662 F A → ∀ n : ℕ, MatrixLinearNs2846 F (PolynomialRingsNs2238 F (n • core_arithmetic_eq_lem_154 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))
  cut : ∀ A B, MatrixLinearNs2662 F A → MatrixLinearNs2662 F B → ∀ (n : ℕ) φ d, φ ≤ n • core_arithmetic_eq_lem_154 id A → MatrixLinearNs2846 F (PolynomialRingsNs2238 F (φ - core_arithmetic_eq_lem_154 id B)) d →
    MatrixLinearNs2846 F (PolynomialRingsNs2238 F φ) (d + I (Fin.cons B fun _ => A) * (n + r).choose r)
  low : ∀ A, MatrixLinearNs2662 F A → ∃ c : ℕ, ∀ n : ℕ,
    ConvexMeasureNs74 F (PolynomialRingsNs2238 F ((n + c) • core_arithmetic_eq_lem_154 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))

end

def IsConvexMeasureExistsPred2 {ι M E : Type} [Field M] [Field E] [Algebra M E] {m : ℕ} (W : Fin m × ι → E) (a : ι → M)
    (A : Fin m → Finset ι) : Fin m × ι ⊕ Fin m → E :=
  Sum.elim W fun j => ∑ i ∈ A j, W (j, i) * algebraMap M E (a i)

def IsArtinGaloisPropPred64 (p : ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E]
    [IsScalarTower F M E], Prop) : Prop :=
  ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E],
    p F M E

section
variable {G : Type} [AddCommGroup G] (C IsPolynomialRingsExistsPred180 : Set G)

structure ComplexAnalyticNs : Prop where
  mvpoly_poly_deriv_exists_lem_52 : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  sub : C ⊆ IsPolynomialRingsExistsPred180
  zero : 0 ∈ IsPolynomialRingsExistsPred180
  prop_fld_132 : ∀ A ∈ IsPolynomialRingsExistsPred180, ∀ B ∈ IsPolynomialRingsExistsPred180, A + B ∈ IsPolynomialRingsExistsPred180

structure Inter {r : ℕ} (I : (Fin (r + 1) → G) → ℝ) : Prop extends ComplexAnalyticNs C IsPolynomialRingsExistsPred180 where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, A j ∈ C) → 0 < I A
  add : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C,
    I (Fin.cons (B + B') A) = I (Fin.cons B A) + I (Fin.cons B' A)
  mono : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C, B' - B ∈ IsPolynomialRingsExistsPred180 → I (Fin.cons B A) ≤ I (Fin.cons B' A)

structure ProdStruct8 {m : ℕ} (I : (Fin m → G) → ℝ) : Prop where
  add : ∀ A, (∀ j, A j ∈ C) → ∀ j, ∀ B ∈ C, ∀ B' ∈ C,
    I (Function.update A j (B + B')) = I (Function.update A j B) + I (Function.update A j B')
  mono : ∀ A A', (∀ j, A j ∈ C) → (∀ j, A' j ∈ C) → (∀ j, A' j - A j ∈ IsPolynomialRingsExistsPred180) → I A ≤ I A'
  hom : ∀ A, (∀ j, A j ∈ C) → ∀ a : Fin m → ℕ, (∀ j, 0 < a j) → I (fun j => a j • A j) = (∏ j, (a j : ℝ)) * I A

structure Pair (r : ℕ) (l : G → G → ℝ) : Prop extends ComplexAnalyticNs C IsPolynomialRingsExistsPred180 where
  pos : ∀ A ∈ C, ∀ B ∈ C, 0 < l A B
  add : ∀ A ∈ C, ∀ B ∈ C, ∀ B' ∈ C, l A (B + B') = l A B + l A B'
  mono : ∀ A ∈ C, ∀ A' ∈ C, ∀ B ∈ C, ∀ B' ∈ C, A' - A ∈ IsPolynomialRingsExistsPred180 → B' - B ∈ IsPolynomialRingsExistsPred180 → l A B ≤ l A' B'
  hom : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b → l (a • A) (b • B) = a ^ r * b * l A B
  lower : ∀ A ∈ C, ∀ B ∈ C, l A A + (r + 1) * l A B ≤ l (A + B) (A + B)
  upper : ∀ A ∈ C, ∀ B ∈ C, ∀ Q ∈ C, ∀ N ∈ C, ∀ a : ℕ, a • Q - A ∈ IsPolynomialRingsExistsPred180 → Q - B ∈ IsPolynomialRingsExistsPred180 →
    (a + 1) * (l (A + B) N - l A N) ≤ r * (a + 1) ^ r * l Q N

structure CombinatoricsGraphNs232 (r : ℕ) (l : G → G → ℝ) (X : G) : Prop extends Pair C IsPolynomialRingsExistsPred180 r l where
  mem : X ∈ C
  dom : ∀ A ∈ C, ∀ B ∈ C, ∃ c : ℕ, c • A - B ∈ IsPolynomialRingsExistsPred180
  convex_measure_eq_lem_7024 : ∀ A ∈ C, ∀ B ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ < l A A - (r + 1) * l A B → ∀ n₀ : ℕ, ∃ n ≥ n₀, n • (A - B) ∈ IsPolynomialRingsExistsPred180 ∧
    ∃ A' ∈ C, n • (A - B) + X - A' ∈ IsPolynomialRingsExistsPred180 ∧ θ * n ^ (r + 1) ≤ l A' A'

end

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
