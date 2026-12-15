module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def IsMatrixLinearPropPred110 (a a' X L r : ℕ) {ι γ β : Type} [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K)
    (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop :=
  polynomialRingsDef_442 r a ^ 2 ≤ a' ∧ 𝒢.s ≤ a ∧ 𝒢.SchemesCurvesNs180 a' X L 6 ∧ 𝒢.WittSubspaceNs36 a X L ξ ∧ 𝒢.CoreArithmeticNs36 X L v u ∧
    card γ ≤ a ∧ (∀ k, 𝒢.MatrixLinearNs2330 X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) ∧
    (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) ∧ (∀ i k, v i (y k) = 0) ∧ abelianHeightsDef_608 v (ξ ∘ I) ≠ 0 ∧
    LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 u y).row ∧ IsMvpolyPolyExistsPred264 a y (ξ ∘ I) ξ

def IsMatrixLinearPropPred52 (b : ℕ) {γ ι μ : Type} {r : ℕ} (y : γ → 𝒢.K) (t : Fin r → 𝒢.K) (ξ : ι → 𝒢.K)
    (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (f : μ → 𝒢.K) : Prop :=
  ∀ v' : Fin r → Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K),
    (∀ i g, v' i (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g) = algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (v i g)) →
    ∀ (O : ValuationSubring (AlgebraicClosure 𝒢.K)) (𝒲 : CoreArithmeticNs88 O b)
      (D : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K)),
      (∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded2 b P →
        algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) = 0 ∨
          algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) ∈ 𝒲.H) →
      (∀ l, 𝒲.MatrixLinearExpansionNs D (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (f l))) →
        ∃ c : Fin r → AlgebraicClosure 𝒢.K, ∀ l, 𝒲.MatrixLinearExpansionNs (D + ∑ i, c i • v' i) (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (ξ l))

def IsMatrixLinearPropPred14 (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.polynomial_rings_eq_lem_4394 v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1

def IsMatrixLinearPropPred100 (n : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.polynomial_rings_eq_lem_4394 v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u ξ) l / 𝒢.z.val (ξ l)
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
end Germ

def MvpolyPolyStruct336 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type)
  [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IsMatrixLinearPropPred110 a a' X L r ξ y I v u →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, Bounded2 (polynomialRingsDef_442 r a) (τ l)) ∧ 𝒢.WittSubspaceNs36 (2 * polynomialRingsDef_442 r a) X (L + sumDef_256 a' 1) f ∧
        LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 u f).row ∧ 𝒢.IsMatrixLinearPropPred52 (polynomialRingsDef_442 r a) y (ξ ∘ I) ξ v f

def MvpolyPolyStruct216 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.IsMatrixLinearPropPred110 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded2 (polynomialRingsDef_442 r a) (τ l)) → 𝒢.WittSubspaceNs36 (2 * polynomialRingsDef_442 r a) X (L + sumDef_256 a' 1) f →
    LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 u f).row → 𝒢.IsMatrixLinearPropPred52 (polynomialRingsDef_442 r a) y (ξ ∘ I) ξ v f →
      𝒢.IsMatrixLinearPropPred14 a' (X ^ size (L + sumDef_256 a' 6)) ξ f v u

def MvpolyPolyStruct238 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.IsMatrixLinearPropPred110 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded2 (polynomialRingsDef_442 r a) (τ l)) → 𝒢.WittSubspaceNs36 (2 * polynomialRingsDef_442 r a) X (L + sumDef_256 a' 1) f →
    LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 u f).row → 𝒢.IsMatrixLinearPropPred52 (polynomialRingsDef_442 r a) y (ξ ∘ I) ξ v f →
      𝒢.IsMatrixLinearPropPred100 a' ξ f v u

def IsMatrixLinearEqPred422 : Prop := CoreArithmeticNs144.ArtinGaloisStruct676 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → MatrixStruct2 → MvpolyPolyCardStruct → MvpolyPolyStruct336
def IsMatrixLinearEqPred1990 : Prop := CoreArithmeticNs144.ArtinGaloisStruct676 → ValStruct28 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → MatrixStruct2 →
  MatrixLinearStruct336 → PrimeStruct38 → MvpolyPolyStruct216
def IsMatrixLinearEqPred1574 : Prop := CoreArithmeticNs144.ArtinGaloisStruct676 → ValStruct28 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → MatrixStruct2 →
  PrimeStruct38 → MvpolyPolyStruct238
def IsMatrixLinearEqPred1390 : Prop := MvpolyPolyStruct336 → MvpolyPolyStruct216 → MvpolyPolyStruct238 → LinIndepStruct12

end Arithmetic2.V.SharpForm
