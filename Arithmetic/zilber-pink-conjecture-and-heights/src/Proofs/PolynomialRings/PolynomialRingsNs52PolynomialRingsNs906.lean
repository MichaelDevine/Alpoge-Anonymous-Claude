module
public import Proofs.PolynomialRings.PolynomialRingsNs52MvpolyPolyEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

def PolynomialRingsNs906 : Prop := CombinatoricsGraphNs518 → ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize e w (q f)) → Bounded2 g P → Bounded2 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def PolynomialRingsNs1898 : Prop := CombinatoricsGraphNs518 → ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) → (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  IsMvpolyPolyEqZeroPred32 (2 * (g + 1) * (card Ψ * e + 1)) y w → IsMvpolyPolyEqZeroPred32 g (Sum.elim y q) (Sum.elim w q')

def MatrixLinearNs724 : Prop := CombinatoricsGraphNs518 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K), (∀ i j, Bounded2 g (M i j)) →
  (∀ i, Bounded2 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j, QuotOfSize ((card ι + 1) * (g + card ι + 1)) w (y j)

def MatrixLinearNs1008 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A →
  ∀ l, (∀ i, QuotOfSize (polynomialRingsDef_74 (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, QuotOfSize (polynomialRingsDef_74 (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def CoreArithmeticNs2590 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ) (κ : ComplexAnalyticNs64 σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.wittSubspaceDef_14 (z.map f) i = f (κ.wittSubspaceDef_14 z i)) ∧ κ.ArtinGaloisStruct12 (z.map f) = f (κ.ArtinGaloisStruct12 z) ∧
    (∀ i, κ.wittSubspaceDef_20 (z.map f) i = Prod.map f (Prod.map f id) (κ.wittSubspaceDef_20 z i)) ∧
    κ.wittSubspaceDef_534 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.wittSubspaceDef_534 z D W l')

def PolynomialRingsLawsNs : Prop := CombinatoricsGraphNs518 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
  (κ : ComplexAnalyticNs64 σ s s' r), s' ≤ card σ → κ.IsLinearRecurrenceEqZeroPred W →
  let z := mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r'
  let b := polynomialRingsDef_1238 (card σ + r) W D l'
  (∀ i, Bounded2 b (κ.wittSubspaceDef_14 z i)) ∧ Bounded2 b (κ.ArtinGaloisStruct12 z) ∧
    (∀ i, Bounded2 b (κ.wittSubspaceDef_20 z i).1 ∧ Bounded2 b (κ.wittSubspaceDef_20 z i).2.1) ∧
    Bounded2 b (κ.wittSubspaceDef_534 z D W l').1 ∧ Bounded2 b (κ.wittSubspaceDef_534 z D W l').2.1

def CombinatoricsGraphNs156 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W}.Finite ∧
    Set.ncard {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W} ≤ polynomialRingsDef_552 (card σ + r) s' W

def MatrixLinearNs2304 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def PolynomialRingsNs1134 : Prop := CombinatoricsGraphNs518 → MatrixLinearNs724 → MatrixLinearNs1008

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
