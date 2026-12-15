module
public import Proofs.PolynomialRings.PolynomialRingsNs52MatrixStruct22

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

def polynomialRingsDef_1138 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (polynomialRingsDef_552 N s' W + 1)

def polynomialRingsDef_146 (N g W D l' : ℕ) : ℕ :=
  100 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + 3) * (N + 1) ^ 2 * (polynomialRingsDef_74 N g + g + 2)

def matrixDef_566 (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)

def matrixDef_224 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := matrixDef_466 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = artinGaloisDef_450 z k) ∨ y = aeval x (matrixDetDerivDef fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else abelianHeightsDef_36 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 z W ∧ (y = κ.ArtinGaloisStruct12 z ∨ (∃ i, y = κ.wittSubspaceDef_14 z i) ∨
      y = (κ.wittSubspaceDef_534 z D W l').1 / (κ.wittSubspaceDef_534 z D W l').2.1 ∨ ∃ i, y = (κ.wittSubspaceDef_20 z i).1 / (κ.wittSubspaceDef_20 z i).2.1))}

def IsMvpolyPolyPropPred144 {σ : Type} {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def MatrixLinearNs1410 : Prop := CombinatoricsGraphNs518 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := matrixDef_224 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ polynomialRingsDef_1138 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (polynomialRingsDef_146 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def PolynomialRingsStruct242 : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A → (∀ i, Bounded2 g (IsMvpolyPolyPropPred144 𝓛 γ' i)) ∧
    IsMvpolyPolyPropPred238 (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (IsMvpolyPolyPropPred144 𝓛 γ' i)) x

def IsMvpolyPolyIdealEqPred30 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (𝓜 : ArtinGaloisNs80 γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (matrix_linear_ne_zero_lem_760 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), PolyDerivProdStruct 𝓜 I → q ∘ co = x →
  MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ abelianHeightsDef_36 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    abelianHeightsDef_36 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = abelianHeightsDef_36 (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), MatrixLinearNs402 I c → IsWittSubspacePropPred52 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f)) ∧
      v (sym f) * abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f) = abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (num f)) →
    (∀ h, Bounded2 (2 * (polynomialRingsDef_462 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      abelianHeightsDef_36 (Sum.elim 𝓛.c c') x h = 0 → abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) h = 0) →
    𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) T v

def IsPolynomialRingsLePred72 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + polynomialRingsDef_1138 N s' W ≤ matrixDef_566 a g ∧ polynomialRingsDef_146 N g W D l' ≤ matrixDef_566 a g ∧
    2 * (polynomialRingsDef_462 N g W D l' + 1) * (polynomialRingsDef_1138 N s' W * polynomialRingsDef_146 N g W D l' + 1) ≤ matrixDef_566 a g ∧
    polynomialRingsDef_552 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ matrixDef_566 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ matrixDef_566 a g ∧
    matrixDef_566 a g ≤ coreArithmeticDef_1626 a g

def PolynomialRingsNs1526 : Prop := MatrixLinearNs1008 → PolynomialRingsNs906 → CoreArithmeticNs2590 → PolynomialRingsLawsNs → CombinatoricsGraphNs156 →
  MatrixLinearNs1410
def PolynomialRingsNs2208 : Prop := CombinatoricsGraphNs518 → PolynomialRingsNs1898 → PolynomialRingsNs1478 → PolynomialRingsNs2024 → PolynomialRingsNs184 → CoreArithmeticNs2590 →
  IsMvpolyPolyIdealEqPred30
def IsPolynomialRingsEqPred1660 : Prop := PolynomialRingsStruct242 → MatrixLinearNs1410 → MatrixLinearNs2304 → CombinatoricsGraphNs156 → IsMvpolyPolyIdealEqPred30 → IsPolynomialRingsLePred72 →
  IsWittSubspaceEqPred100

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
