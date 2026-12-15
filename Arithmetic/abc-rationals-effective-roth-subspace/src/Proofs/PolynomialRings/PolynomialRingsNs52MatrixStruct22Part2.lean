import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRingsNs906Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

structure MatrixStruct22 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r)
    (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.PolynomialRingsNs10 g
  degree : ∀ i, (MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.ArtinGaloisNs1958 x V A
  normal : ∀ b, 𝓛.IsMatrixDerivSumEqZeroPred x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = matrixDef_466 𝒩.ε x V A ν
  named : ∀ k φ, artinGaloisDef_450 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDetDerivDef fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else mvpolyPolyDef_56 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((matrixDef_466 𝒩.ε x V A ν).A (.inl i))
    ((matrixDef_466 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  val_fld_5714 : ∀ f, (𝒩.artin_galois_eq_lem_7100 f).IsLinearRecurrenceEqZeroPred W
  IsSubmoduleMatrixDetExistsPred2 : ∀ f, (∃ p, q (nm p) = (𝒩.artin_galois_eq_lem_7100 f).ArtinGaloisStruct12 (matrixDef_466 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_14 (matrixDef_466 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  core_arithmetic_prop_of_matrix_lem_110 : ∀ f, PolynomialRingsRepresentsNs q (𝒩.artin_galois_eq_lem_7100 f).real (some (𝒩.classes.β f))
      ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_534 (matrixDef_466 𝒩.ε x V A ν) D W l') ∧
    ∀ i, PolynomialRingsRepresentsNs q (𝒩.artin_galois_eq_lem_7100 f).real (𝒩.classes.z f i)
        ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_20 (matrixDef_466 𝒩.ε x V A ν) i)

def PolynomialRingsNs1478 : Prop := CombinatoricsGraphNs518 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, mvpolyPolyDef_56 c z.x (𝓛.ρ i) = 0 ∧ (MatrixLinearNs1236.PolynomialRingsNs14.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (matrixDetDerivDef fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, mvpolyPolyDef_56 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mvpolyPolyDef_56 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def PolynomialRingsNs2024 : Prop := CombinatoricsGraphNs518 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      mvpolyPolyDef_56 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          mvpolyPolyDef_56 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def PolynomialRingsNs184 : Prop := CombinatoricsGraphNs518 → CoreArithmeticNs2590 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.artin_galois_eq_lem_7100 f).Regular2 z W ∧ PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (some (𝒩.classes.β f))
    ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_534 z D W l') ∧ ∀ i, PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (𝒩.classes.z f i)
        ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_20 z i)

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
