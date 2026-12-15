import Proofs.PolynomialRings.PolynomialRingsNs52MatrixStruct22Part2

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

def polynomialRingsDef_1138 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (polynomialRingsDef_552 N s' W + 1)

def polynomialRingsDef_146 (N g W D l' : ℕ) : ℕ :=
  100 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + 3) * (N + 1) ^ 2 * (polynomialRingsDef_74 N g + g + 2)

def matrixDef_224 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (ε : Fin s ≃ σ)
    (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := matrixDef_466 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = artinGaloisDef_450 z k) ∨ y = aeval x (matrixDetDerivDef
      fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mvpolyPolyDef_56 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 z W ∧ (y = κ.ArtinGaloisStruct12 z ∨ (∃ i, y = κ.wittSubspaceDef_14 z i) ∨
      y = (κ.wittSubspaceDef_534 z D W l').1 / (κ.wittSubspaceDef_534 z D W l').2.1 ∨ ∃ i, y =
          (κ.wittSubspaceDef_20 z i).1 / (κ.wittSubspaceDef_20 z i).2.1))}

def IsMvpolyPolyPropPred144 {σ : Type} {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def MatrixLinearNs1410 : Prop := CombinatoricsGraphNs518 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := matrixDef_224 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ polynomialRingsDef_1138 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (polynomialRingsDef_146 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def PolynomialRingsStruct242 : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
    (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A → (∀ i, Bounded2 g (IsMvpolyPolyPropPred144 𝓛 γ' i)) ∧
    IsMvpolyPolyPropPred238 (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (Sum.elim 𝓛.c c') (IsMvpolyPolyPropPred144 𝓛 γ' i)) x

def IsMvpolyPolyIdealEqPred30 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ
      𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (matrix_linear_ne_zero_lem_760 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), IsMvpolyPolyPropPred122 𝓜 I → q ∘ co = x →
  MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x (num
        f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), IsMvpolyPolyPropPred66 I
      c →
    WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c T Θ v → (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (mvpolyPolyDef_56 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f)) ∧
      v (sym f) * mvpolyPolyDef_56 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f) = mvpolyPolyDef_56 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (num
          f)) →
    (∀ h, Bounded2 (2 * (polynomialRingsDef_462 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      mvpolyPolyDef_56 (Sum.elim 𝓛.c c') x h = 0 → mvpolyPolyDef_56 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) h = 0) →
    𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) T v

def PolynomialRingsNs1526 : Prop := MatrixLinearNs1008 → PolynomialRingsNs906 → CoreArithmeticNs2590 → PolynomialRingsLawsNs →
  CombinatoricsGraphNs156 → MatrixLinearNs1410
def PolynomialRingsNs2208 : Prop := CombinatoricsGraphNs518 → PolynomialRingsNs1898 → PolynomialRingsNs1478 → PolynomialRingsNs2024 → PolynomialRingsNs184 →
  CoreArithmeticNs2590 → IsMvpolyPolyIdealEqPred30

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
