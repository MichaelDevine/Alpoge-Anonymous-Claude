import Proofs.CoreArithmetic.HMatrixLinearNs130
import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt
import Proofs.ArtinGalois.NCoreArithmeticNs1748

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology Metric
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 IC IsCoeffNatDegMvpolyLePred)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.N (CoreArithmeticNs1748 ArtinGaloisNs846)
open scoped IntermediateField

abbrev matrix_linear_exists_lem_470 {n : ℕ} (l : ℕ) (A : CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs1920 n (ZMod l) := A.map Int.cast
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
def IsArtinGaloisMemPred14 (ζ : ℂ) : Prop := IsIntegral ℤ ζ ∧ C.ζ 3 ∈ ℚ⟮ζ⟯
structure CoreArithmeticNs428 (ζ : ℂ) (m l Y : ℕ) where
  k : ℕ
  j : ℕ
  G : Subgroup (Equiv.Perm (Fin k))
  red : G →* CoreArithmeticNs1920 D.n (ZMod l)
  ι : D.core_arithmetic_eq_of_matrix_lem_476 3 →* G
  b : IsPolynomialRingsEqPred490 D.n ℝ → Fin m × Fin k → ℂ
  card : k ≤ Y ∧ Nat.card G ≤ Y
  artin_galois_prop_lem_1672 : ∀ a, (fun x => b x a) ∈ D.IsNormAbsExistsPred8
  core_arithmetic_eq_of_matrix_lem_476 : ∀ γ, red (ι γ) = matrix_linear_exists_lem_470 l γ.1.1
  polynomial_rings_eq_lem_5700 : ∀ γ, ∀ x ∈ D.X, ∀ a ω i,
    b (arithmeticAction γ.1 x) (a, (ι γ).1 ω) * C.θ 3 x i ^ j = b x (a, ω) * C.θ 3 (arithmeticAction γ.1 x) i ^ j
  galois_mem_lem_4 : ∀ σ x x' u, σ ζ = ζ → C.SchemesCurvesNs244 σ x x' u → ∃ g : G, red g = matrix_linear_exists_lem_470 l (u l) ∧ ∀ i a ω,
    σ (b x (a, ω) / C.θ 3 x i ^ j) = b x' (a, g.1 ω) / C.θ 3 x' i ^ j
  small : ∀ i, ∃ p, IsCoeffNatDegMvpolyLePred p Y ∧ ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (mvpolyPolyDef_146 (linear_recurrence_le_lem (C.θ 3) i x)) (b x a / C.θ 3 x i ^ j) = 0
  sep : ∀ x ∈ D.X, ∀ ω ω', (∀ a, b x (a, ω) = b x (a, ω')) → ω = ω'
variable {C}
def CoreArithmeticNs428.U {ζ m l Y} (Λ : CoreArithmeticNs428 C ζ m l Y) (c₀ : Fin (C.r 3)) (x : IsPolynomialRingsEqPred490 D.n ℝ) (a : Fin m × Fin Λ.k) : ℂ := Λ.b x a / C.θ 3 x c₀ ^ Λ.j
def CoreArithmeticNs428.absDef_436 {ζ m l Y} (Λ : CoreArithmeticNs428 C ζ m l Y) {F : Type} (g : Λ.G) (U : Fin m × Fin Λ.k → F) (a : Fin m × Fin Λ.k) : F := U (a.1, g.1 a.2)
variable (C)
def IsCoreArithmeticExistsPred432 (ζ : ℂ) (m : ℕ) : Prop := ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ l : ℕ, l.Prime ∧ Z < l ∧ l ≤ Z ^ c ∧ ¬ l ∣ N ∧ Nonempty (CoreArithmeticNs428 C ζ m l (Z ^ c))
def IsFinrankSubmoduleAbsExistsPred (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ ζ m, IsArtinGaloisMemPred14 (S.C D) ζ ∧ IsCoreArithmeticExistsPred432 (S.C D) ζ m

def SumStruct174 : Prop := ∀ (P ι κ : Type) [Fintype ι] [Fintype κ] (e : ι → P → ℂ) (f : κ → P → ℂ) (r : ι → ℂ) (s : κ → ℂ),
  (∀ p, (∀ i, IsAlgebraic ℚ (e i p)) ∧ (∀ i, IsAlgebraic ℚ (f i p)) ∧ (∑ i, r i * e i p) * (∑ i, s i * f i p) ≠ 0 ∧
    IsAlgebraic ℚ ((∑ i, r i * e i p) * ∑ i, s i * f i p)) →
  (∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (b i)) →
    (∀ p, (∑ i, a i * e i p) * ∑ i, b i * f i p = 0) → a = 0 ∨ b = 0) → ∀ i j, IsAlgebraic ℚ (r i * s j)
def IsContNormAbsExistsPred : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (φ : κ → MvPowerSeries (Fin n) ℂ),
  (∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) → ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ,
    ((c * P.totalDegree : ℕ) : ℕ∞) < (aeval φ P).order → aeval φ P = 0
def core_arithmetic_le_lem_90 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : ℂ) : CoreArithmeticNs1920 D.n ℂ := a • D.mvpoly_poly_coeff_ne_zero_lem y + a⁻¹ • D.pm y + (1 - D.mvpoly_poly_coeff_ne_zero_lem y - D.pm y)
def IsFinrankNcardAbsLePred8 : Prop := ∀ (D : PolynomialRingsNs280) y, D.CombinatoricsGraphNs366 y → ∃ (K : AlgClosureLoc10) (s : List (ℂ ≃+* ℂ)), FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
  (∀ i j, D.mvpoly_poly_coeff_ne_zero_lem y i j ∈ K ∧ D.pm y i j ∈ K) ∧ (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧
  (∀ (σ : ℂ ≃+* ℂ) a b, Commute ((core_arithmetic_le_lem_90 D y a).map σ) (core_arithmetic_le_lem_90 D y b)) ∧
  ∀ a ∈ K, a ≠ 0 → ∃ g, D.MatrixLinearNs62 D g ∧ matrix_linear_eq_lem_120 D g y = y ∧ g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod
def IsPolynomialRingsLePred174 : Prop := ∀ (D : PolynomialRingsNs280), ∀ y ∈ D.X, (∀ i j, IsAlgebraic ℚ (D.mvpoly_poly_coeff_ne_zero_lem y i j)) → ∃ (N₀ : ℕ) (Δ : Finset (D.core_arithmetic_eq_of_matrix_lem_476 3)), 0 < N₀ ∧
  ∀ (O : ValuationSubring ℂ) (w : CoreArithmeticNs1920 D.n ℤ), O.valuation (N₀ : ℂ) = 1 → O.valuation (w.det : ℂ) = 1 →
    (∀ a i j, O.valuation ((w * ad D.L ℤ a - ad D.L ℤ (w *ᵥ a) * w) i j : ℂ) < 1) →
    (∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0) → ∀ i, O.valuation ((w *ᵥ a - a) i : ℂ) < 1) →
    (∀ δ ∈ Δ, ∀ (σ : ℂ ≃+* ℂ) i j, O.valuation (((1 - (D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ.1 y)).map σ) * w.map (Int.cast : ℤ → ℂ) *
      (D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ.1 y)).map σ : CoreArithmeticNs1920 D.n ℂ) i j) < 1) → ∀ i j, O.valuation ((w - 1) i j : ℂ) < 1
def IsPolynomialRingsEqPred248 : Prop := Lie.IsFinrankClosedConvexExistsPred → Lie.CoreArithmeticNs1244 → N.PolynomialRingsMapsNs → N.IsArtinGaloisExistsPred448 → IsMvpolyPolyExistsPred248 → IsPolynomialRingsLePred174
def IsMatrixLinearEqPred548 : Prop := ComplexAnalyticNs6.IsDiffExistsPred10 → ComplexAnalyticNs6.ArtinGaloisStruct8 → ComplexAnalyticNs6.IsMatrixDetDerivEqPred → F.SchemesCurvesNs34 → IsZetaLseriesExistsPred2 → InjStruct50 → SumStruct174 → MatrixLinearNs2598
def IsArtinGaloisEqPred122 : Prop := F.CanonicalHeights → F.IsAbsMemPred16 → F.SchemesCurvesNs34 → ComplexAnalyticNs6.IsDiffExistsPred10 → ComplexAnalyticNs6.ArtinGaloisStruct8 → ComplexAnalyticNs6.IsMatrixDetDerivEqPred → CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8 → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → IsFinrankExistsPred106 → IsZetaLseriesExistsPred2 → MatrixLinearNs2598 → IsPolyPrimeSeparableExistsPred → IsFinrankNcardAbsLePred8 → IsPolynomialRingsLePred174 → IsContNormAbsExistsPred →
  N.SumStruct4 → N.IsCardNormExistsPred6 → ∀ S, IsFinrankSubmoduleAbsExistsPred S

def IsAbsNeZeroPred40 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, CoreArithmeticNs1650 T (x i) Y (2 ^ Y)) →
  Module.finrank (CoreArithmeticNs98 T) (IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x)) ≤ Y → (∀ φ : mvpolyPolyDef_588 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ 𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∈ 𝔪
def ArtinGaloisStruct128 : Prop := ∀ (σ L F : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] [Field F] (T : σ → L)
  (E : IntermediateField (CoreArithmeticNs98 T) L) (φ ψ : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* F), IsTranscendenceBasis ℚ T → (∀ a : polynomial_rings_mem_of_mvpoly_poly_lem_112 T, (a : L) ∈ E → φ a = ψ a) →
    ∃ ρ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a ∈ E, ρ a = a) ∧ ∀ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, val φ (ρ a) = val ψ a
def ArtinGaloisNs1938 {σ L : Type} [Field L] [CharZero L] (T : σ → L) (V : ValuationSubring L) (a : L) : Prop :=
  ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → a ∈ O ∧ ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, ArtinGaloisNs846 (mvpolyPolyDef_146 T) O g → g a = a
def IsMvpolyPolyCoeffEqZeroPred8 : Prop := PureShimura.N.CoreArithmeticNs186 fun σ L _ _ _ T => ∀ (V : ValuationSubring L) (g : L ≃ₐ[CoreArithmeticNs98 T] L) η (Q : Polynomial (MvPolynomial σ ℤ))
  (ν : σ →₀ ℕ), (∀ i, T i ∈ V) → ArtinGaloisNs846 (mvpolyPolyDef_146 T) V g → ArtinGaloisNs1938 T V η → Q.eval₂ (mvpolyPolyDef_146 T) (g η - η) = 0 → ν.degree = (Q.coeff 0).totalDegree →
    V.valuation (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : L) < 1
def IsValExistsPred98 : Prop := PureShimura.N.CoreArithmeticNs186 fun _ L _ _ _ T => ∀ i₀ (V : ValuationSubring L) (φ : L) (A : ℕ), (∀ i, T i ∈ V) → φ ≠ 0 →
  V.valuation (A.factorial : L) = 1 → ArtinGaloisNs1938 T V φ → (∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → T i₀ ^ A / φ ∈ O) →
    ∃ a ≤ A, ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation φ = O.valuation (T i₀) ^ a
def CoreArithmeticNs786 {n : ℕ} {K : Type} [Field K] [CharZero K] (Ψ : Finset K) (N e : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ Ψ) ∧ (∀ ψ ∈ Ψ, N * ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 t) ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (j : K →+* L),
    (∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → (∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ) ∧ ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∨
      ∃ ψ ∈ Ψ, ∃ ψ' ∈ Ψ, ∃ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 t, (ι (j ψ) - j ψ) * j b = N * j ψ')) ∧
    ∀ (σ : Type) [Fintype σ] (T : σ → L) (i₀ : σ) (f : Fin n ↪ σ) (W : ValuationSubring ℂ) (q : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* ℂ)
      (V : ValuationSubring L) (A E : ℕ), IsTranscendenceBasis ℚ T → 0 < E →
      (∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i)) → 
      (∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) →
      val q (T i₀) ≠ 0 → W.valuation (val q (T i₀)) < 1 → W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1 →
      (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) →
      ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → ∀ ψ ∈ Ψ, O.valuation (j ψ) = O.valuation (T i₀) ^ (e * E * a ψ)
def IsArtinGaloisExistsPred304 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K),
  AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) → ∃ (Ψ : Finset K) (N e : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) ∧ ∀ a, ∃ t : Fin n → K, CoreArithmeticNs786 Ψ N e a t
def IsArtinGaloisEqPred1344 : Prop := N.IsValProdExistsPred2 → IsValExistsPred98 → MatrixLinearNs2372.CurveReduction.MvpolyPolyTotDegStruct6 → IsArtinGaloisExistsPred304
def IsIdealExistsPred12 : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (O : ValuationSubring ℂ) (z π t : ℂ) (l E j : ℕ), l.Prime → 0 < E → z ∈ k → π ∈ k →
  π ≠ 0 → O.valuation π < 1 → (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ j →
  ¬ l ∣ j → O.valuation (E : ℂ) = 1 → t ^ E = z → ∃ σ, MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1728 O σ ∧ (∀ x ∈ k, σ x = x) ∧
    ∀ (ε : ℂ) (i : ℕ), ε ^ E = 1 → ε ^ l ^ i = 1 → ∃ r : ℕ, ε = (σ t / t) ^ r
def IsPolynomialRingsExistsPred142 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (h : Ideal R → R), (∀ P : Ideal R, P.IsPrime → h P ∉ P) →
  ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ ∀ Q : Ideal R, Q.IsPrime → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q
def IsWittSubspacePropPred38 (P : ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6), ℂ → Prop) : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) ζ, IsArtinGaloisMemPred14 C ζ → P D C ζ
def MatrixLinearNs2764 {F : Type} [CommRing F] (u : Fin (C.r 3) → F) : Prop := ∃ T ∈ C.𝒯 3, ∏ c ∈ T, u c ≠ 0
def IsMvpolyPolyExistsPred210 : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ c₀, ∃ 𝓔 : Finset (MvPolynomial (Option (Fin (C.r 3))) ℤ), ∀ u, MatrixLinearNs2764 C u →
  ((∀ f ∈ 𝓔, aeval (fun o : Option _ => o.elim ζ u) f = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ linear_recurrence_le_lem (C.θ 3) c₀ x = u)
def IsMvpolyPolyExistsPred98 : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m l Y (Λ : CoreArithmeticNs428 C ζ m l Y) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, ∀ U', C.θ 3 x c₀ ≠ 0 → C.θ 3 x' c₀ ≠ 0 →
  (∀ f : MvPolynomial (Option (Fin (C.r 3)) ⊕ Fin m × Fin Λ.k) ℤ,
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ x)) (Λ.U c₀ x)) f = 0 →
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ x')) U') f = 0) → ∃ g, U' = Λ.absDef_436 g (Λ.U c₀ x')
def ConvexMeasureStruct12 : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m, ∃ c : ℕ, ∀ l Y (Λ : CoreArithmeticNs428 C ζ m l Y), 2 ≤ Y → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ x ∈ D.X, ∀ c₀ (O : ValuationSubring ℂ), C.θ 3 x c₀ ≠ 0 → O.valuation (N : ℂ) = 1 → (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def IsPolynomialRingsEqPred238 : Prop := IsMvpolyPolyExistsPred210 → IsMvpolyPolyExistsPred98 → IsAbsNeZeroPred40 → ConvexMeasureStruct12
end PureShimura.H
