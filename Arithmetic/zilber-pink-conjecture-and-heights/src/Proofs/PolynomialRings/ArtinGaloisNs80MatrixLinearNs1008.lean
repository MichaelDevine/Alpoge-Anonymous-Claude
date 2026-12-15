import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1274
import Proofs.WittSubspace.RelativeFormDefsOrder

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

def MatrixLinearNs1008 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSize (polynomialRingsDef_74 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSize (polynomialRingsDef_74 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def MatrixLinearNs2304 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def PolynomialRingsNs1134 : Prop := CombinatoricsGraphNs518 → MatrixLinearNs724 → MatrixLinearNs1008

structure MatrixStruct22 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.PolynomialRingsNs10 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : ArtinGaloisNs1958 𝓛 c₀ x V A
  normal : ∀ b, IsMatrixDerivSumEqZeroPred 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = matrixDef_466 𝒩.ε x V A ν
  named : ∀ k φ, artinGaloisDef_450 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDetDerivDef fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else abelianHeightsDef_36 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((matrixDef_466 𝒩.ε x V A ν).A (.inl i))
    ((matrixDef_466 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  val_fld_5714 : ∀ f, (𝒩.artin_galois_eq_lem_7100 f).IsLinearRecurrenceEqZeroPred W
  IsSubmoduleMatrixDetExistsPred2 : ∀ f, (∃ p, q (nm p) = (𝒩.artin_galois_eq_lem_7100 f).ArtinGaloisStruct12 (matrixDef_466 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_14 (matrixDef_466 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  core_arithmetic_prop_of_matrix_lem_110 : ∀ f, PolynomialRingsRepresentsNs q (𝒩.artin_galois_eq_lem_7100 f).real (some (𝒩.classes.β f))
      ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_534 (matrixDef_466 𝒩.ε x V A ν) D W l') ∧
    ∀ i, PolynomialRingsRepresentsNs q (𝒩.artin_galois_eq_lem_7100 f).real (𝒩.classes.z f i) ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_20 (matrixDef_466 𝒩.ε x V A ν) i)

def PolynomialRingsNs1478 : Prop := CombinatoricsGraphNs518 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, abelianHeightsDef_36 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDetDerivDef fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, abelianHeightsDef_36 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else abelianHeightsDef_36 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def PolynomialRingsNs2024 : Prop := CombinatoricsGraphNs518 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, abelianHeightsDef_36 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, abelianHeightsDef_36 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def PolynomialRingsNs184 : Prop := CombinatoricsGraphNs518 → CoreArithmeticNs2590 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.artin_galois_eq_lem_7100 f).Regular2 z W ∧ PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (some (𝒩.classes.β f)) ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_534 z D W l') ∧
    ∀ i, PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (𝒩.classes.z f i) ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_20 z i)

def matrixDef_224 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := matrixDef_466 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = artinGaloisDef_450 z k) ∨ y = aeval x (matrixDetDerivDef fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else abelianHeightsDef_36 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 z W ∧ (y = κ.ArtinGaloisStruct12 z ∨ (∃ i, y = κ.wittSubspaceDef_14 z i) ∨
      y = (κ.wittSubspaceDef_534 z D W l').1 / (κ.wittSubspaceDef_534 z D W l').2.1 ∨ ∃ i, y = (κ.wittSubspaceDef_20 z i).1 / (κ.wittSubspaceDef_20 z i).2.1))}

def MatrixLinearNs1410 : Prop := CombinatoricsGraphNs518 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := matrixDef_224 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ polynomialRingsDef_1138 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (polynomialRingsDef_146 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def PolynomialRingsStruct242 : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c₀ x V A → (∀ i, Bounded2 g (IsMvpolyPolyPropPred144 𝓛 γ' i)) ∧
    IsMvpolyPolyPropPred238 (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (IsMvpolyPolyPropPred144 𝓛 γ' i)) x

def IsMvpolyPolyIdealEqPred30 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (𝓜 : ArtinGaloisNs80 γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (matrix_linear_ne_zero_lem_760 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), PolyDerivProdStruct 𝓜 I → q ∘ co = x →
  MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ abelianHeightsDef_36 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    abelianHeightsDef_36 (Sum.elim c₀ c') x (den f) * q (sym f) = abelianHeightsDef_36 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), MatrixLinearNs402 I c → IsWittSubspacePropPred52 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f)) ∧
      v (sym f) * abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f) = abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (num f)) →
    (∀ h, Bounded2 (2 * (polynomialRingsDef_462 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      abelianHeightsDef_36 (Sum.elim c₀ c') x h = 0 → abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) h = 0) →
    𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) T v

def PolynomialRingsNs1526 : Prop := MatrixLinearNs1008 → PolynomialRingsNs906 → CoreArithmeticNs2590 → PolynomialRingsLawsNs → CombinatoricsGraphNs156 →
  MatrixLinearNs1410

def PolynomialRingsNs2208 : Prop := CombinatoricsGraphNs518 → PolynomialRingsNs1898 → PolynomialRingsNs1478 → PolynomialRingsNs2024 → PolynomialRingsNs184 → CoreArithmeticNs2590 →
  IsMvpolyPolyIdealEqPred30

def AbelianHeightsNs466 : Prop := PolynomialRingsStruct242 → MatrixLinearNs1410 → MatrixLinearNs2304 → CombinatoricsGraphNs156 → IsMvpolyPolyIdealEqPred30 → CoreArithmeticNs3886 →
  IsWittSubspaceEqPred100

end Arithmetic2.RelativeForm.ArtinGaloisNs80
