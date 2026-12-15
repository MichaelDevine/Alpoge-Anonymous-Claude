import Proofs.PolynomialRings.PolynomialRingsNs52LawsMvpolyPolyEq
import Proofs.WittSubspace.RelativeFormDefsOrderPart2

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

def MatrixLinearNs1008 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.PolynomialRingsNs10 g →
      ArtinGaloisNs1958 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSize (polynomialRingsDef_74 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSize (polynomialRingsDef_74 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def MatrixLinearNs2304 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def PolynomialRingsNs1134 : Prop := CombinatoricsGraphNs518 → MatrixLinearNs724 → MatrixLinearNs1008

structure MatrixStruct22 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.PolynomialRingsNs10 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : ArtinGaloisNs1958 𝓛 c₀ x V A
  normal : ∀ b, IsMatrixDerivSumEqZeroPred 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = matrixDef_466 𝒩.ε x V A ν
  named : ∀ k φ, artinGaloisDef_450 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDetDerivDef fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
      if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else abelianHeightsDef_36 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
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
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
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
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      abelianHeightsDef_36 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, abelianHeightsDef_36 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def PolynomialRingsNs184 : Prop := CombinatoricsGraphNs518 → CoreArithmeticNs2590 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.artin_galois_eq_lem_7100 f).Regular2 z W ∧ PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (some (𝒩.classes.β f))
      ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_534 z D W l') ∧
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
      y = (κ.wittSubspaceDef_534 z D W l').1 / (κ.wittSubspaceDef_534 z D W l').2.1 ∨ ∃ i, y =
          (κ.wittSubspaceDef_20 z i).1 / (κ.wittSubspaceDef_20 z i).2.1))}

def MatrixLinearNs1410 : Prop := CombinatoricsGraphNs518 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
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
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), PolyDerivProdStruct 𝓜 I → q ∘ co = x →
  MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ abelianHeightsDef_36 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    abelianHeightsDef_36 (Sum.elim c₀ c') x (den f) * q (sym f) = abelianHeightsDef_36 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), MatrixLinearNs402 I c →
      IsWittSubspacePropPred52 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f)) ∧
      v (sym f) * abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (den f) = abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) (num f)) →
    (∀ h, Bounded2 (2 * (polynomialRingsDef_462 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      abelianHeightsDef_36 (Sum.elim c₀ c') x h = 0 → abelianHeightsDef_36 (c ∘ matrix_linear_ne_zero_lem_760) (v ∘ co) h = 0) →
    𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) T v

def PolynomialRingsNs1526 : Prop := MatrixLinearNs1008 → PolynomialRingsNs906 → CoreArithmeticNs2590 → PolynomialRingsLawsNs →
    CombinatoricsGraphNs156 →
  MatrixLinearNs1410

def PolynomialRingsNs2208 : Prop := CombinatoricsGraphNs518 → PolynomialRingsNs1898 → PolynomialRingsNs1478 → PolynomialRingsNs2024 → PolynomialRingsNs184 →
    CoreArithmeticNs2590 →
  IsMvpolyPolyIdealEqPred30

def AbelianHeightsNs466 : Prop := PolynomialRingsStruct242 → MatrixLinearNs1410 → MatrixLinearNs2304 → CombinatoricsGraphNs156 →
    IsMvpolyPolyIdealEqPred30 → CoreArithmeticNs3886 →
  IsWittSubspaceEqPred100

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

namespace MatrixLinearNs2304

def polynomial_rings_eq_lem_4394 {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem submodule_eq_of_matrix_lem_12 {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (polynomial_rings_eq_lem_4394 A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end MatrixLinearNs2304

open MatrixLinearNs2304 in
theorem matrix_linear_eq_lem_8940 : MatrixLinearNs2304 := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' F (polynomial_rings_eq_lem_4394 A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (polynomial_rings_eq_lem_4394 A ν ∘ a)) := by
    rw [h_mem_hyp_2074, submodule_eq_of_matrix_lem_12 A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (polynomial_rings_eq_lem_4394 A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, polynomial_rings_eq_lem_4394]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.One
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

namespace PolynomialRingsNs184

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hB : CombinatoricsGraphNs518) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem mvpoly_poly_inj_le_lem_8 (hB : CombinatoricsGraphNs518) {τ : Type} (i : τ) :
    Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem mvpoly_poly_eq_lem_34 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) :
    Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem mvpoly_poly_le_lem_90 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) :
    Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem polynomial_rings_eq_lem_1812 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : WittSubspaceNs788 ι s s' r' S)
    (k : ConvexMeasureStruct ι s s' r') : artinGaloisDef_450 (z.map f) k = f (artinGaloisDef_450 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem polynomial_rings_prop_lem_1510 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : WittSubspaceNs788 ι s s' r' S) :
    (mvpolyPolyDef_210 ι s s' r').map (aeval (R := ℤ) (artinGaloisDef_450 z)).toRingHom = z := by
  cases z
  simp [WittSubspaceNs788.map, mvpolyPolyDef_210, artinGaloisDef_450]

private theorem polynomial_rings_eq_lem_5616 (hN : CoreArithmeticNs2590) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : ComplexAnalyticNs64 σ s s' r) {R : Type} [CommRing R] (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.wittSubspaceDef_14 z i = aeval (artinGaloisDef_450 z) (κ.wittSubspaceDef_14 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.ArtinGaloisStruct12 z = aeval (artinGaloisDef_450 z) (κ.ArtinGaloisStruct12 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.wittSubspaceDef_20 z i = Prod.map (aeval (artinGaloisDef_450 z)) (Prod.map (aeval (artinGaloisDef_450 z)) id)
        (κ.wittSubspaceDef_20 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.wittSubspaceDef_534 z D W l' = Prod.map (aeval (artinGaloisDef_450 z)) (Prod.map (aeval (artinGaloisDef_450 z)) id)
        (κ.wittSubspaceDef_534 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (artinGaloisDef_450 z)).toRingHom
      (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')
  rw [polynomial_rings_prop_lem_1510] at h
  exact h

open scoped Classical in
def mvpolyPolyDef_834 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : WittSubspaceNs788 ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : ConvexMeasureStruct ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, artinGaloisDef_450 name k = some (nm p) then X (.inr h.choose) else 0

private theorem polynomial_rings_prop_lem_1470 (hB : CombinatoricsGraphNs518) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : WittSubspaceNs788 ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : ConvexMeasureStruct ι s s' r') :
    Bounded2 1 (mvpolyPolyDef_834 (γ := γ) name nm k) := by
  unfold mvpolyPolyDef_834
  split_ifs
  exacts [mvpoly_poly_inj_le_lem_8 hB _, mvpoly_poly_le_lem_90 hB 1]

private theorem polynomial_rings_eq_lem_1082 {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : WittSubspaceNs788 ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_step_hyp_49634 : ∀ k φ, artinGaloisDef_450 name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : ConvexMeasureStruct ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (mvpolyPolyDef_834 name nm k) = artinGaloisDef_450 (name.map fun o => o.elim 0 u) k := by
  rw [polynomial_rings_eq_lem_1812]
  unfold mvpolyPolyDef_834
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : artinGaloisDef_450 name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h_step_hyp_49634 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {PolynomialRingsNs1906 γ Ξ S : Type} [CommRing S]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {R : Type} [CommRing R] (θ : PolynomialRingsNs1906 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : PolynomialRingsNs1906 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial PolynomialRingsNs1906 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : CombinatoricsGraphNs518) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : PolynomialRingsNs1906 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (h_step_hyp_38046 : IsMvpolyPolyEqZeroPred32 G y w)
    {mvpolyPolyMvpolyDef_202 : PolynomialRingsNs1906 → F}
    {primeSpectrumIdealPrimeSpectrumDef_10 : PolynomialRingsNs1906 → S} (hy : ∀ k, aeval y (θ k) = mvpolyPolyMvpolyDef_202 k) (hw : ∀ k, aeval w (θ k) = primeSpectrumIdealPrimeSpectrumDef_10 k)
    {P Q : MvPolynomial PolynomialRingsNs1906 ℤ}
    (hP : Bounded2 b P) (hQ : Bounded2 b Q) (o : Option Ξ)
    (h : aeval mvpolyPolyMvpolyDef_202 Q * o.elim 1 (y ∘ .inr) = aeval mvpolyPolyMvpolyDef_202 P) :
    aeval primeSpectrumIdealPrimeSpectrumDef_10 Q * o.elim 1 (w ∘ .inr) = aeval primeSpectrumIdealPrimeSpectrumDef_10 P := by
  have hP' := (hB PolynomialRingsNs1906 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB PolynomialRingsNs1906 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded2 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [mvpoly_poly_eq_lem_34 hB 1, mvpoly_poly_inj_le_lem_8 hB _]
  have hE : Bounded2 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (witt_subspace_prop_of_mvpoly_poly_lem_190 hB (Nat.le_succ _) hn)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (by omega) hs
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : PolynomialRingsNs1906 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_232 θ u e he, polynomial_rings_eq_of_mvpoly_poly_lem_232 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_step_hyp_38046 _ hE (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12 y mvpolyPolyMvpolyDef_202 hy, h, sub_self])
  rwa [matrix_linear_eq_of_mvpoly_poly_lem_12 w primeSpectrumIdealPrimeSpectrumDef_10 hw, sub_eq_zero] at h0

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_180 (hB : CombinatoricsGraphNs518) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : PolynomialRingsNs1906 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (h_step_hyp_38046 : IsMvpolyPolyEqZeroPred32 G y w) {mvpolyPolyMvpolyDef_202 : PolynomialRingsNs1906 → F} {primeSpectrumIdealPrimeSpectrumDef_10 : PolynomialRingsNs1906 → S} (hy : ∀ k, aeval y (θ k) = mvpolyPolyMvpolyDef_202 k)
    (hw : ∀ k, aeval w (θ k) = primeSpectrumIdealPrimeSpectrumDef_10 k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (core_arithmetic_eq_lem_15176 : ∀ p, w (.inr p) = v (nm p)) (core_arithmetic_eq_lem_13698 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial PolynomialRingsNs1906 ℤ × MvPolynomial PolynomialRingsNs1906 ℤ × ℤ × ℤ) (h₁ : Bounded2 b Y.1) (h₂ : Bounded2 b Y.2.1)
    (h : PolynomialRingsRepresentsNs q core_arithmetic_eq_lem_13698 μ (Prod.map (aeval mvpolyPolyMvpolyDef_202) (Prod.map (aeval mvpolyPolyMvpolyDef_202) id) Y)) :
    PolynomialRingsRepresentsNs v core_arithmetic_eq_lem_13698 μ (Prod.map (aeval primeSpectrumIdealPrimeSpectrumDef_10) (Prod.map (aeval primeSpectrumIdealPrimeSpectrumDef_10) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval mvpolyPolyMvpolyDef_202 Y.1 = 0 := h
    have := transfer hB hG hθ h_step_hyp_38046 hy hw h₁ (mvpoly_poly_le_lem_90 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval primeSpectrumIdealPrimeSpectrumDef_10 Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_step_hyp_38046 hy hw h₁ h₂ (some p)
      (by show aeval mvpolyPolyMvpolyDef_202 Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval primeSpectrumIdealPrimeSpectrumDef_10 Y.2.1 * w (.inr p) = aeval primeSpectrumIdealPrimeSpectrumDef_10 Y.1 at this
    rwa [core_arithmetic_eq_lem_15176, hp] at this

end PolynomialRingsNs184

open PolynomialRingsNs184 in
theorem polynomial_rings_le_lem_700 : PolynomialRingsNs184 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h_eq_hyp_5914 h_step_hyp_38046 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_eq_hyp_5914.val_fld_5714 f
  obtain ⟨h_step_hyp_48218, hbase, h_step_hyp_1538, h_eq_hyp_1620⟩ := polynomial_rings_eq_lem_6874 hB σ s 𝓛.s r r' D W l' (𝒩.artin_galois_eq_lem_7100 f) hs hl
  have hG : 2 * polynomialRingsDef_1238 (card σ + r) W D l' + 2 ≤ polynomialRingsDef_462 (card σ + r) g W D l' := by
    unfold polynomialRingsDef_462
    omega
  have hθ := polynomial_rings_prop_lem_1470 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := polynomial_rings_eq_lem_1082 𝒩.name nm h_eq_hyp_5914.named c₀ q
  rw [h_eq_hyp_5914.names] at hy
  have hw := polynomial_rings_eq_lem_1082 𝒩.name nm h_eq_hyp_5914.named c v
  obtain ⟨h_step_hyp_40364, h_step_hyp_61620, h_step_hyp_60978, h_step_hyp_35846⟩ := polynomial_rings_eq_lem_5616 hN (𝒩.artin_galois_eq_lem_7100 f) (matrixDef_466 𝒩.ε x V A ν) D W l'
  obtain ⟨h_step_hyp_3314, h_step_hyp_58640, h_step_hyp_39350, h_step_hyp_21648⟩ := polynomial_rings_eq_lem_5616 hN (𝒩.artin_galois_eq_lem_7100 f) z D W l'
  have unit : ∀ P, Bounded2 (polynomialRingsDef_1238 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (artinGaloisDef_450 (matrixDef_466 𝒩.ε x V A ν)) P → IsUnit (aeval (artinGaloisDef_450 z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_step_hyp_38046 hy hw hP (mvpoly_poly_eq_lem_34 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_eq_hyp_5914.IsSubmoduleMatrixDetExistsPred2 f).1
    rw [h_step_hyp_58640]
    exact unit _ hbase p (hp.trans h_step_hyp_61620)
  · obtain ⟨p, hp⟩ := (h_eq_hyp_5914.IsSubmoduleMatrixDetExistsPred2 f).2 i
    rw [h_step_hyp_3314]
    exact unit _ (h_step_hyp_48218 i) p (hp.trans (h_step_hyp_40364 i))
  · have h := (h_eq_hyp_5914.core_arithmetic_prop_of_matrix_lem_110 f).1
    rw [h_step_hyp_35846] at h
    rw [h_step_hyp_21648]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_180 hB hG hθ h_step_hyp_38046 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_eq_hyp_5914.classes f).1) _ h_eq_hyp_1620.1 h_eq_hyp_1620.2 h
  · have h := (h_eq_hyp_5914.core_arithmetic_prop_of_matrix_lem_110 f).2 i
    rw [h_step_hyp_60978] at h
    rw [h_step_hyp_39350]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_180 hB hG hθ h_step_hyp_38046 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((h_eq_hyp_5914.classes f).2 i) _ (h_step_hyp_1538 i).1 (h_step_hyp_1538 i).2 h

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end
