import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.WittSubspace.UWittSubspaceNs114
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs768
open Matrix Complex MvPolynomial PureShimura PureShimura.H PureShimura.PolynomialRingsNs280 NumberField
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 MatrixLinearNs1270 IsCoeffNatDegMvpolyLePred)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisNs1728)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open CoreArithmeticNs1418 (E)
open PureShimura.H.PolynomialRingsNs2178 (MatrixLinearNs556)

def CoreArithmeticNs3798 {σ L : Type} [Field L] (T : σ → L) (a : L) (X : ℕ) : Prop := ∃ p, IsCoeffNatDegMvpolyLePred p X ∧ p.eval₂ (mvpolyPolyDef_146 T) a = 0
def IsPolynomialRingsLePred180 : Prop := ∀ j R, ContainsSpecialLinear R → R + 2 * j ≤ E 1 R → E j R ≤ A 3 R
def IsSumLtPred2 : Prop := ∀ (σ τ L : Type) [Fintype σ] [Fintype τ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w : τ → L) a (X ν : ℕ),
  ContainsSpecialLinear X → Fintype.card τ ≤ X → 0 < ν → ν ≤ X → (∀ i, CoreArithmeticNs3798 T (ν * w i) X) → CoreArithmeticNs3798 w a X → CoreArithmeticNs3798 T (ν ^ MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred X * a) (E 1 X)
def MatrixLinearNs2598 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (X : ℕ), ContainsSpecialLinear X →
  (∀ (q : Polynomial (MvPolynomial σ ℤ)) a, q.natDegree ≤ X → (∀ k, MatrixLinearNs1270 (q.coeff k) X (2 ^ X)) → q.eval₂ (mvpolyPolyDef_146 T) a = 0 →
    CoreArithmeticNs3798 T (mvpolyPolyDef_146 T q.leadingCoeff * a) (E 1 X)) ∧
  ∀ s : Finset L, s.card ≤ X → (∀ a ∈ s, CoreArithmeticNs3798 T a X) → (∃ p, IsCoeffNatDegMvpolyLePred p (E 1 X) ∧ ∀ a ∈ s, p.eval₂ (mvpolyPolyDef_146 T) a = 0) ∧
    ∃ F, F ≠ 0 ∧ MatrixLinearNs1270 F (E 1 X) (2 ^ E 1 X) ∧ ∀ a ∈ s, CoreArithmeticNs3798 T (mvpolyPolyDef_146 T F / a) (E 2 X)
structure HeightGap {κ : Type} (s : κ → ℂ) (G : MatrixLinearNs556 κ) (pt : mvpolyPolyDef_588 G.x →+* ℂ) (X Z : ℕ) : Prop where
  le : G.n ≤ X ∧ G.M ≤ X
  int : ∀ i, CoreArithmeticNs3798 G.x (G.M * G.ξ i) X
  matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ j, CoreArithmeticNs3798 G.ξ (G.x j) X
  ev : ∀ i, val pt (G.ξ i) = s i
  abelian_heights_eq_lem_3072 : ∀ a, CoreArithmeticNs3798 G.x a Z → val pt a = 0 → a = 0
  rel : ∀ f : MvPolynomial κ ℤ, MatrixLinearNs1270 f X (2 ^ X) → aeval s f = 0 → aeval G.ξ f = 0
  alg : ∀ P : MvPolynomial κ ℂ, PolynomialRingsNs8 X P → eval s P = 0 → eval (fun i => G.j (G.ξ i)) P = 0
def IsArtinGaloisExistsPred130 : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → ℂ) (k R : ℕ), ContainsSpecialLinear R → Fintype.card κ ≤ R →
  ∃ G pt X, R ≤ X ∧ X ≤ E ((k + R + 9) * (R + 1)) R ∧ G.n ≤ R ∧ HeightGap s G pt X (E k X)
def IsCardExistsPred54 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K) (X Y : ℕ), ContainsSpecialLinear X → n ≤ X →
  E (20 * n + 20) X ≤ Y → AlgebraicIndependent ℚ x → Φ.card ≤ X → (∀ φ ∈ Φ, φ ≠ 0 ∧ CoreArithmeticNs3798 x φ X) → ∃ (Ψ : Finset K) (N e : ℕ),
    Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧ N ≤ Y ∧ e ≤ Y ∧ Ψ.card ≤ Y ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ CoreArithmeticNs3798 x ψ Y) ∧
      ∀ a, ∃ t : Fin n → K, CoreArithmeticNs786 Ψ N e a t ∧ ∀ ψ ∈ Ψ, CoreArithmeticNs3798 t (N * ψ) Y
def IsAbsNeZeroPred40 : Prop := ∀ n R : ℕ, ContainsSpecialLinear R → n ≤ R → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, MatrixLinearNs2372.CurveReduction.CoreArithmeticNs1650 T (x i) Y (2 ^ Y)) →
  Module.finrank (CoreArithmeticNs98 T) (IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x)) ≤ Y → (∀ φ : mvpolyPolyDef_588 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ E 2 R ∧ ∀ 𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∈ 𝔪
def IsFinrankValExistsPred4 : Prop := ∀ (ζ : ℂ) R, ContainsSpecialLinear R → IsIntegral ℤ ζ → PolynomialRingsNs410 R ζ → ∃ c : ℕ, c ≤ E 5 R ∧ 0 < c ∧ U.WittSubspaceNs114 c ζ ∧
  (∀ O σ, O.valuation (c : ℂ) = 1 → ArtinGaloisNs1728 O σ → σ ζ = ζ) ∧
  ∀ (k : AlgClosureLoc10) [NumberField k], ∃ (k' : AlgClosureLoc10) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (ζ : ℂ)
def IsMvpolyPolyIffPred28 (R : ℕ) : Prop := ∀ c₀, ∃ 𝓟 : Set (MvPolynomial (Fin (C.r 3)) ℂ), (∀ P ∈ 𝓟, PolynomialRingsNs8 R P) ∧ ∀ u, MatrixLinearNs2764 C u →
  ((∀ P ∈ 𝓟, eval u P = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ linear_recurrence_le_lem (C.θ 3) c₀ x = u)
def MatrixLinearNs942 (R : ℕ) : Prop := ContainsSpecialLinear R ∧ C.r 3 + 2 ≤ R ∧ PolynomialRingsNs410 R ζ ∧ IsMvpolyPolyIffPred28 C R
def PolynomialRingsNs1590 (m c : ℕ) : Prop := ∀ l Y (Λ : CoreArithmeticNs428 C ζ m l Y), 2 ≤ Y → ∀ x ∈ D.X, ∀ c₀, C.θ 3 x c₀ ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def IsFinrankLogPrimeIffPred (t : Bool) (m₀ m c : ℕ) : Prop := ∀ y (k : AlgClosureLoc10) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.ArtinGaloisNs846 k y →
  C.PolynomialRingsNs56 k y η → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (ArtinGaloisNs2700 C y O ↔ ¬ t) ∧ (t → ∃ σ, ArtinGaloisNs1728 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_step_hyp_33918 ∈ ℱ,
    ∃ (I : CoreArithmeticNs30 C m) (x : _) (k' : AlgClosureLoc10) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ ArtinGaloisNs1958 I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ IsArtinGaloisPropPred134 I ζ m₀ c P' x y' v h_step_hyp_33918 w
theorem prime_iff_lem_32 (t : Bool) : H.MatrixLinearNs812 t ↔ IsWittSubspacePropPred38 fun _ C ζ => ∀ m₀, IsPolynomialRingsLtPred34 C → ∃ m c, IsFinrankLogPrimeIffPred C ζ t m₀ m c := Iff.rfl
def ConvexMeasureStruct12 : Prop := IsWittSubspacePropPred38 fun _ C ζ => ∀ m R, MatrixLinearNs942 C ζ R → m ≤ R → PolynomialRingsNs1590 C ζ m (A 3 R)
open Classical in
def IsCompactNormExistsPred : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, IsPolynomialRingsLtPred34 C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p)) →
  ContainsSpecialLinear X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → PolynomialRingsNs1590 C ζ m₀ X → (∀ ψ ∈ Ψ, CoreArithmeticNs3798 t (N * ψ) X) →
  ∀ a m (I : CoreArithmeticNs30 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), CoreArithmeticNs786 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → ArtinGaloisNs1958 I ζ x (fun i => y i) → E 9 X ≤ P → y I.z ≠ 0 →
    IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → IsArtinGaloisPropPred134 I ζ m₀ (E 9 X) P x y v 𝒬 w
def MatrixLinearNs812 (t : Bool) : Prop := IsWittSubspacePropPred38 fun _ C ζ => ∀ m₀ R, MatrixLinearNs942 C ζ R → m₀ ≤ R → IsPolynomialRingsLtPred34 C → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ IsFinrankLogPrimeIffPred C ζ t m₀ m c
def IsPolynomialRingsEqPred238 : Prop := IsPolynomialRingsLePred180 → MatrixLinearNs2598 → IsArtinGaloisExistsPred130 → IsAbsNeZeroPred40 → IsMvpolyPolyExistsPred210 → IsMvpolyPolyExistsPred98 → ConvexMeasureStruct12
def IsConvexMeasureEqPred40 : Prop := MatrixLinearNs2598 → IsPolynomialRingsExistsPred170 → IsMvpolyPolyExistsPred98 → IsIdealExistsPred12 → IsMvpolyPolyCoeffEqZeroPred8 → N.IsValProdExistsPred2 → IsCompactNormExistsPred
def IsPolynomialRingsEqPred64 : Prop := IsPolynomialRingsLePred180 → IsFinrankValExistsPred4 → ConvexMeasureStruct12 → IsPolynomialRingsExistsPred170 → MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68 → MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct → MatrixLinearNs812 true
def IsMatrixLinearEqPred1704 : Prop := IsPolynomialRingsLePred180 → IsSumLtPred2 → MatrixLinearNs2598 → IsArtinGaloisExistsPred130 → IsCardExistsPred54 → IsFinrankValExistsPred4 → ConvexMeasureStruct12 → IsCompactNormExistsPred → MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankExistsPred134 → MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct → MatrixLinearNs812 false
end PureShimuraBounds.PolynomialRingsNs768
