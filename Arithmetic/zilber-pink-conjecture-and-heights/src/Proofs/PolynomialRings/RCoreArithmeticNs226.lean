import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticEqPart2
import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct

set_option autoImplicit false
noncomputable section
namespace MixedShimura.R
open Matrix Complex MvPolynomial PureShimura PureShimura.H PureShimura.PolynomialRingsNs280 NumberField
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 ArtinGaloisClosureNs tensor_liouville_le_lem_2)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 AnalyticMvpolyPolyStruct IsMultiplicativeSpectrumPoint)
open OptimalSubvarieties.MatrixLinearNs1842 (IsMvpolyPolyCoeffNeZeroPred ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94)
abbrev CoreArithmeticNs226 := ValuationSubring ℂ → Prop
def LinearRecurrenceNs138 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (v : CoreArithmeticNs1920 D.n ℤ) : Submodule ℤ (CoreArithmeticNs1920 D.n ℤ) := Submodule.span ℤ {w | IsSumExistsPred54 D y v w}
def IsMvpolyPolyIdealExistsPred162 : Prop := ∀ (D : PolynomialRingsNs280) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 g (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), 2 ≤ X → PolynomialRingsNs10 X h →
  MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, MatrixLinearNs774 4 (R.ρ j γ).1.1 1) → IsCardExistsPred20 X S Γ →
  IsMvpolyPolyExpExistsPred16 R c₀ X S → ∃ r y n β convex_measure_exists_lem_240 T, MvpolyPolyStruct194 R (mvpolyPolyMvpolyDef_446 h) S Γ X r y n β convex_measure_exists_lem_240 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.core_arithmetic_eq_of_matrix_lem_476 3), IsComplexAnalyticMemPred8 D U (R.pt false s.2.1) → D.MatrixLinearNs80 U N v →
      ConvexMeasurePermNs D (R.pt false s.2.1) (X ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∃ w ∈ LinearRecurrenceNs138 D (R.pt false s.2.1) v, ∀ i v',
          ((∃ b, MatrixLinearNs2860 D (fun u => R.pt false (β i u).1) b ∧ MatrixLinearNs2860 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) →
            R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) → ArtinGaloisClosureNs K c fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l w) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → ArtinGaloisClosureNs K c fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l w) v' (κ i) (T i) γ false)
def CanonicalHeights : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m n, PolynomialRingsNs2324 C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CoreArithmeticNs30 C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), ArtinGaloisNs2300 I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N₀ v →
  ConvexMeasurePermNs D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (CoreArithmeticNs1070 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < CoreArithmeticNs1070 ∧ CoreArithmeticNs1070 ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y), l.Prime → ¬ l ∣ CoreArithmeticNs1070 → 2 ≤ Y → ∃ w ∈ LinearRecurrenceNs138 D (x false) v,
    ∃ (G : CoreArithmeticNs3620 Λ L) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : mvpolyPolyDef_588 T →+* ℂ) (O : ValuationSubring L), ArtinGaloisNs2300 I ζ x S X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ∧ G.ConvexMeasureSitesNs2 I ξ ∧ G.IsArtinGaloisEqPred476 I (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16) x ∧
      CoreArithmeticNs82 T (G.K T ξ) (T 0 * aeval T J) ∧ MatrixLinearNs2372.CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, MatrixLinearNs100 Λ G.U (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[CoreArithmeticNs98 T] L), B.card * K ≤ c * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) ∧ IsSaturated O B ∧
        ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ I.z)) < 1 → CoreArithmeticNs170 Λ (matrix_linear_exists_lem_470 l w) v' ξ G.U (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) I.t → tensor_liouville_le_lem_2 (G.K T ξ) σ ∈ B
def IsArtinGaloisPropPred134 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {m : ℕ} (I : CoreArithmeticNs30 C m) (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → IsPolynomialRingsEqPred490 D.n ℝ) {k : AlgClosureLoc10} (y : Fin m → k) (𝒬 : CoreArithmeticNs226) : Prop :=
  (∀ O, 𝒬 O → (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1) ∧
  ∀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ N₁ : ℕ, 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ v, CombinatoricsGraphAlgNs C (x false) v → ∃ v',
    ∀ O O' : ValuationSubring ℂ, 𝒬 O → (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → O.valuation (N₁ : ℂ) = 1 →
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → CoreArithmeticNs3660 I Λ (matrix_linear_exists_lem_470 l v) v' P x (fun i => y i) O' I.t
def IsFinrankPrimeValExistsPred : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m₀ m c₁, PolynomialRingsNs2324 C → IsCoreArithmeticExistsPred432 C ζ m₀ → IsPolynomialRingsLtPred34 C → ∃ c : ℕ, ∀ (I : CoreArithmeticNs30 C m) x (k : AlgClosureLoc10) [NumberField k]
  (y : Fin m → k) (P : ℕ) 𝒬, ArtinGaloisNs1958 I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → 2 ≤ P → IsArtinGaloisPropPred134 I ζ m₀ c₁ P x y 𝒬 →
  ConvexMeasurePermNs D (x false) (P ^ c) ∨ ConvexMeasureNs1494 k 𝒬 (ht y / P + P ^ c)
open Classical in
def TensorLiouvilleNs18 : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : CoreArithmeticNs30 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : CoreArithmeticNs226),
    CoreArithmeticNs786 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → ArtinGaloisNs1958 I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    IsArtinGaloisPropPred134 I ζ m₀ c P x y 𝒬
def MatrixLinearNs812 (t : Bool) : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m₀, ∃ m c : ℕ, ∀ y y' (k : AlgClosureLoc10) [NumberField k] ξ (P : ℕ), IsArtinGaloisEqPred1890 C y k ξ → C.ArtinGaloisNs846 k y' → 2 ≤ P →
  ∃ ℱ : Finset CoreArithmeticNs226, ℱ.card ≤ P ^ c ∧ ConvexMeasureNs1494 k (fun O => (ArtinGaloisNs2700 C y O ↔ ¬ t) ∧
      (t → IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y')) O ∧ y' ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y}) ∧ ∀ 𝒬 ∈ ℱ, ¬ 𝒬 O) (ht ξ / P + P ^ c) ∧
    ∀ 𝒬 ∈ ℱ, ∃ (I : CoreArithmeticNs30 C m) (x : _) (k' : AlgClosureLoc10) (_ : NumberField k') (η : Fin m → k'), k ≤ k' ∧ x false = y ∧ ArtinGaloisNs1958 I ζ x (fun i => η i) ∧
      η I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c * Module.finrank ℚ k ∧ ht η ≤ P ^ c * (ht ξ + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' η ∧ IsArtinGaloisPropPred134 I ζ m₀ c P' x η 𝒬
def IsPolynomialRingsEqPred1378 : Prop := IsPrimeIffPred24 → IsMvpolyPolyIdealExistsPred162
def IsArtinGaloisEqPred1822 : Prop := IsMvpolyPolyIdealExistsPred162 → CanonicalHeights
def IsArtinGaloisEqPred2000 : Prop := OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752 → OptimalSubvarieties.MatrixLinearNs1842.IsValNormNeZeroPred → IsWittSubspaceEqPred1356 → CanonicalHeights → IsFinrankPrimeValExistsPred
def IsMatrixLinearEqPred1704 : Prop := OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752 → OptimalSubvarieties.MatrixLinearNs1842.CardStruct → TensorLiouvilleNs18 → MatrixLinearNs812 false
def IsArtinGaloisEqPred1830 : Prop := OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752 → IsFinrankPrimeValExistsPred → MatrixLinearNs812 true → MatrixLinearNs812 false → ∀ S : WittSubspaceNs1120, (∀ D, IsPolynomialRingsLtPred34 (S.C D)) → IsFinrankSubmoduleAbsExistsPred S → IsPolynomialRingsEqPred S → IsArtinGaloisExistsPred198 S
end MixedShimura.R
