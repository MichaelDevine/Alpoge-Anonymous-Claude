import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open MvPolynomial Filter MatrixLinearNs2372.F
open OptimalSubvarieties (artinGaloisDef_56 polynomialRingsDef_528 IsComplexAnalyticEqPred292)

structure TensorLiouvilleNs24 : Type 1 where
  A : Type
  κ : Type
  [fin : Fintype κ]
  X : Set A
  θ : A → κ → ℂ
  𝒯 : Finset (Finset κ)
  PolynomialRingsNs272 : Set A → Prop
  sp : A → Set A
  CoreArithmeticNs2664 : Set A → ℕ → Prop
  ζ : ℂ
  Id : ℕ → A → Prop
  model : ArtinGaloisNs80 X θ 𝒯
  spec : Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ
  alg : IsAlgebraic ℚ ζ
  orbit : AbelianHeightsNs6 X θ sp CoreArithmeticNs2664
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    PolynomialRingsDegreesNs K d (θ p) → ¬ CoreArithmeticNs78 X θ sp V p → CoreArithmeticNs2664 (sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : A), (∀ a ∈ K, σ a = a) ∧ ArtinGaloisNs4 X θ σ p p' ∧ Id c p'
attribute [instance] TensorLiouvilleNs24.fin
namespace TensorLiouvilleNs24
variable (S S' : TensorLiouvilleNs24)
abbrev matrixLinearDef_510 (W : Set S.A) : ℕ := dim S.X (polynomial_rings_iff_lem_218 S.θ) W
def sd (p : S.A) : ℕ := S.matrixLinearDef_510 (S.sp p)
def mvpolyPolyIdealDef_142 (p : S.A) : ℕ := artinGaloisDef_56 AlgebraicNumbers (S.θ p)
def MatrixLinearNs2860 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) (q : S.A) : Prop :=
  q ∈ S.X ∧ ∀ f ∈ IsMvpolyPolyCoeffExistsPred32 S.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
structure MatrixLinearNs100 where
  R : S.A → S'.A → Prop
  lam : ℕ
  mem : ∀ p p', R p p' → p ∈ S.X ∧ p' ∈ S'.X ∧ IsComplexAnalyticEqPred292 AlgebraicNumbers (S.θ p) (S'.θ p') ∧ S.sd p ≤ S'.sd p' + lam ∧
    S'.sd p' + artinGaloisDef_56 (polynomialRingsDef_528 AlgebraicNumbers (S'.θ p')) (S.θ p) ≤ S.sd p
  cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, OptimalSubvarieties.Over AlgebraicNumbers f) ∧ ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')
def Core : Prop := ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) q, (∀ m, p m ∈ S.X) → S.MatrixLinearNs2860 AlgebraicNumbers 𝒰 p q →
  ∀ᶠ m in (𝒰 : Filter ℕ), S.sd q + S.mvpolyPolyIdealDef_142 (p m) ≤ S.sd (p m) + S.mvpolyPolyIdealDef_142 q
end TensorLiouvilleNs24
variable {ι : Type} (S : ι → TensorLiouvilleNs24) (a : ι)
def IsDisjointCardExistsPred : Prop := ∀ V, Closed2 (S a).X (IsMvpolyPolyCoeffExistsPred32 (S a).θ AlgebraicNumbers) V → Subvariety (S a).X (polynomial_rings_iff_lem_218 (S a).θ) V →
  ∃ (n : ℕ) (b : Fin n → ι) (R : ∀ i, (S a).MatrixLinearNs100 (S (b i))), ∀ p ∈ V, 0 < (S a).mvpolyPolyIdealDef_142 p → ∃ i p' W,
    Subvariety (S a).X (polynomial_rings_iff_lem_218 (S a).θ) W ∧ p ∈ W ∧ W ⊆ V ∧ (∀ w ∈ W, (R i).R w p') ∧ (S (b i)).mvpolyPolyIdealDef_142 p' = 0 ∧ 0 < (S a).matrixLinearDef_510 W ∧
      (S (b i)).sd p' + (R i).lam + (S a).mvpolyPolyIdealDef_142 p ≤ (S a).sd p + (S a).matrixLinearDef_510 W
def MatrixLinearNs1842 : Prop := ∃ (J : Type) (b : J → ι) (R : ∀ j, (S a).MatrixLinearNs100 (S (b j))) (G : ∀ j, (S a).A → (S (b j)).A → Prop)
  (n : J → ℕ) (N : ℕ), (∃ j, ∀ p ∈ (S a).X, ∃ p', G j p p') ∧ ∀ j, n j ≤ N ∧
    (∀ p p', G j p p' → (R j).R p p' ∧ (S (b j)).sd p' + (R j).lam ≤ (S a).sd p) ∧
    (∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p p' p₁ p₁', G j p p' → ArtinGaloisNs4 (S a).X (S a).θ σ p p₁ →
      ArtinGaloisNs4 (S (b j)).X (S (b j)).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c, ∃ F : Finset J, ∀ p p', G j p p' → (S (b j)).Id c p' → ∃ j' ∈ F, n j < n j' ∧ ∃ p'', G j' p p''
def MatrixLinearNs1362 : Prop := ∀ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ → IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → ∃ (b : ι) (e : ℕ → (S a).A → (S b).A),
    (∀ p ∈ (S a).X, (∀ k, e k p ∈ (S b).X ∧ (S b).mvpolyPolyIdealDef_142 (e k p) = artinGaloisDef_56 K ((S a).θ p) + n ∧ (S b).sd (e k p) ≤ (S a).sd p + n) ∧
      ∃ k, (S b).sd (e k p) = (S a).sd p + n) ∧
    ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A), (∀ m, p m ∈ (S a).X) →
      ∃ q, (S a).MatrixLinearNs2860 K 𝒰 p q ∧ ∀ k, (S b).MatrixLinearNs2860 AlgebraicNumbers 𝒰 (fun m => e k (p m)) (e k q)
def IsPolynomialRingsLePred174 : Prop := ∀ (ι : Type) (S : ι → TensorLiouvilleNs24), (∀ a, IsDisjointCardExistsPred S a ∧ MatrixLinearNs1842 S a) → ∀ a, (S a).Core
def IsMatrixLinearEqPred322 : Prop := ∀ (ι : Type) (S : ι → TensorLiouvilleNs24) a, (∀ a, (S a).Core) → MatrixLinearNs1362 S a → IsAbsEqPred30 (S a).X (polynomial_rings_iff_lem_218 (S a).θ) (S a).PolynomialRingsNs272
end MixedShimura
