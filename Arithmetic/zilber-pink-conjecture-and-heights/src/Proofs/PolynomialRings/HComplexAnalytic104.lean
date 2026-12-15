import Proofs.ArtinGalois.HEqv

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology Metric NumberField
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 IsArtinGaloisPropPred116 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 ArtinGaloisNs1728 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 IsMultiplicativeSpectrumPoint)
def complexAnalyticDef_104 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, Eqv D ((R / (R - ‖t - z‖)) ^ c) (β z) (β t)
def IsMvpolyPolyExistsPred290 : Prop := ∀ (D : PolynomialRingsNs280) (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) Γ j, AnalyticMvpolyPolyStruct h S Γ → IsConnected S →
    ∃ U, ComplexAnalyticNs6.CombinatoricsGraphNs4 D ((fun p => R.pt j p.2.1) '' S) ((fun γ => (R.ρ j γ).1) '' Γ) U
def CardStruct106 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ U V y N, D.ArtinGaloisNs1668 U y → D.ArtinGaloisNs1668 V y → V ≤ U → (∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ V) →
  D.deriv_sum_eq_of_coeff_lem V = V → D.SchemesCurvesNs30 U N → ∃ N' ≤ (N + 2) ^ c, D.SchemesCurvesNs30 V N'
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {m n : ℕ} (I : CoreArithmeticNs30 C m) {L : Type} [Field L] [CharZero L] {g : CoreArithmeticNs1034}
abbrev MatrixLinearNs1090 (g : CoreArithmeticNs1034) (n m : ℕ) := WittSubspaceNs134 g (Option (Fin n)) (Fin m)
structure CoreArithmeticNs1474 (ζ : ℂ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (R : CoreArithmeticInjNs2 D g)
    (S : Set (MatrixLinearNs1090 g n m)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop where
  bas : IsTranscendenceBasis ℚ T ∧ ∀ i, ξ i ∈ mvpolyPolyDef_588 T
  nd : ¬ X 0 ∣ J ∧ PolynomialRingsNs10 Y (mvpolyPolyMvpolyDef_4 J) ∧ J.totalDegree ≤ Y
  polynomial_rings_iff_lem_290 : AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) S Γ ∧ IsConnected S ∧ IsCardExistsPred20 Y S Γ ∧ ∀ γ ∈ Γ, ∀ j, MatrixLinearNs774 4 (R.ρ j γ).1.1 1
  matrix_linear_nonempty_lem_12 : ∀ p ∈ S, ArtinGaloisNs1958 I ζ (R.pt · p.2.1) p.2.2 ∧ ∃ φ : mvpolyPolyDef_588 T →+* ℂ, p.1 = mvpolyPolyDef_574 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[CoreArithmeticNs98 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ mvpolyPolyDef_588 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvpolyPolyDef_146 T J) ^ k
def IsPolynomialRingsPropPred40 {ζ m₀ l Y} {Λ : CoreArithmeticNs428 C ζ m₀ l Y} (G : CoreArithmeticNs3620 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) (R : CoreArithmeticInjNs2 D g) (φ : L → ℂ) (p : MatrixLinearNs1090 g n m) :
    Prop := p.1 = mvpolyPolyDef_574 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.IsArtinGaloisEqPred476 I φ (R.pt · p.2.1)
def MatrixLinearStruct116 (P : ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (_ : ℂ) (m n : ℕ) (L : Type) [Field L] [CharZero L],
    CoreArithmeticNs30 C m → (Fin (n + 1) → L) → (Fin m → L) → ℕ → Prop) : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m n, PolynomialRingsNs2324 C → ∃ c : ℕ,
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] I T ξ, P D C ζ m n L I T ξ c
def IsExpNormAbsExistsPred2 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), ∃ c : ℝ, ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ normSumProdDef D (C.θ 3) (C.𝒯 3) y →
  ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ‖arithmeticAction γ y‖ ≤ c * (1 + Y)
def IsPolynomialRingsExistsPred170 : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ (σ : ℂ ≃+* ℂ) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, C.θ 3 x c₀ ≠ 0 → σ ζ = ζ →
  (∀ c, σ (linear_recurrence_le_lem (C.θ 3) c₀ x c) = linear_recurrence_le_lem (C.θ 3) c₀ x' c) → ∃ u, C.SchemesCurvesNs244 σ x x' u
def IsPolynomialRingsExistsPred364 : Prop := MatrixLinearStruct116 fun D _ ζ _ _ _ _ _ I T ξ c => ∀ x S X Z ev N, ArtinGaloisNs2300 I ζ x S X Z T ξ ev N → X ^ c ≤ Z → ∃ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g),
  ∃ J 𝒮 Γ, CoreArithmeticNs1474 I ζ T ξ (X ^ c) J R 𝒮 Γ ∧ ∃ p ∈ 𝒮, p.1 = mvpolyPolyDef_574 (fun i => val ev (T i)) ∧ (R.pt · p.2.1) = x ∧ p.2.2 = S
def IsPolynomialRingsExistsPred442 : Prop := MatrixLinearStruct116 fun D _ ζ _ _ _ _ _ I T ξ c => ∀ S X Z ev N Y J g (R : CoreArithmeticInjNs2 D g) 𝒮 Γ,
  ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → CoreArithmeticNs1474 I ζ T ξ Y J R 𝒮 Γ → IsMvpolyPolyExpExistsPred16 R c Y 𝒮
def IsPolynomialRingsEqPred1450 : Prop := MatrixLinearStruct116 fun _ C ζ _ _ L _ _ I T ξ c => ∀ S X Z ev N m₀ l Y (Λ : CoreArithmeticNs428 C ζ m₀ l Y) (G : CoreArithmeticNs3620 Λ L),
  ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → G.ConvexMeasureSitesNs2 I ξ → (∀ j a, CoreArithmeticNs1650 T (N ^ Y * G.U j a) ((X + Y) ^ c) (2 ^ (X + Y) ^ c)) ∧
    FiniteDimensional (CoreArithmeticNs98 T) (G.K T ξ) ∧ Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) ≤ X * Y ^ 2
def IsPolynomialRingsExistsPred454 : Prop := MatrixLinearStruct116 fun D C ζ _ _ L _ _ I T ξ _ => ∀ Y J g (R : CoreArithmeticInjNs2 D g) 𝒮 Γ m₀ l Y' (Λ : CoreArithmeticNs428 C ζ m₀ l Y'), CoreArithmeticNs1474 I ζ T ξ Y J R 𝒮 Γ →
  ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ G : CoreArithmeticNs3620 Λ L, G.ConvexMeasureSitesNs2 I ξ ∧ IsPolynomialRingsPropPred40 I G T ξ R G.j p₀ ∧
    (∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, IsPolynomialRingsPropPred40 I G T ξ R (val φ) p) ∧
    (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ IsPolynomialRingsPropPred40 I G T ξ R (fun a => G.j (σ a)) p) ∧
    ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, IsPolynomialRingsPropPred40 I G T ξ R (fun a => G.j (σ a)) p
def IsMvpolyPolyPrimeEqPred2 : Prop := MatrixLinearStruct116 fun D C ζ _ _ L _ _ I T ξ _ => ∀ x S X Z ev N Y J g (R : CoreArithmeticInjNs2 D g) 𝒮 Γ m₀ l Y' (Λ : CoreArithmeticNs428 C ζ m₀ l Y') (G : CoreArithmeticNs3620 Λ L),
  ArtinGaloisNs2300 I ζ x S X Z T ξ ev N → CoreArithmeticNs1474 I ζ T ξ Y J R 𝒮 Γ → 2 ≤ Y' → G.ConvexMeasureSitesNs2 I ξ → CoreArithmeticNs82 T (G.K T ξ) (T 0 * aeval T J)
def IsPolynomialRingsExistsPred118 (R : CoreArithmeticInjNs2 D g) (β : ℂ → TensorLiouvilleUltraNs g (Fin m)) (κ : D.core_arithmetic_eq_of_matrix_lem_476 3) : Prop := ∃ b, C.θ 3 b I.c₀ ≠ 0 ∧
  MatrixLinearNs2860 D (fun u => R.pt false (β u).1) b ∧ MatrixLinearNs2860 D (fun u => R.pt true (β u).1) (arithmeticAction κ.1 b)
def CombinatoricsGraphNs804 : Prop := MatrixLinearStruct116 fun D _ ζ _ _ _ _ _ I T ξ _ => ∀ X (Y : ℕ) J g (R : CoreArithmeticInjNs2 D g) 𝒮 Γ r y k β convex_measure_exists_lem_240 M, Is I X ξ →
  CoreArithmeticNs1474 I ζ T ξ Y J R 𝒮 Γ → MvpolyPolyStruct194 R (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) 𝒮 Γ Y r y k β convex_measure_exists_lem_240 M → ∀ i, IsMvpolyPolyAnalyticExistsPred4 r y (fun u => (β i u).2 I.z) ∧
    ((∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) → (I.t → ∃ κ, IsPolynomialRingsExistsPred118 I R (β i) κ) ∧ (¬ I.t → R.ρ false (M i) ≠ 1))
def IsPrimeNeZeroPred16 : Prop := MatrixLinearStruct116 fun D C ζ _ _ _ _ _ I T ξ _ => ∀ Y J g (R : CoreArithmeticInjNs2 D g) 𝒮 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) r y β (e : ℕ) (M γ : Γ) κ u₀ O
  m₀ l Y' (Λ : CoreArithmeticNs428 C ζ m₀ l Y') v v', CoreArithmeticNs1474 I ζ T ξ Y J R 𝒮 Γ → MatrixLinearNs118 𝒮 r y β → CoreArithmeticNs28 r y u₀ O → l.Prime →
  (∀ u ∈ MatrixLinearNs4, β (u + e) = IsAbsEqPred26 M.1 (β u)) → IsNilpotent ((R.ρ false M).1.1 - 1) → (I.t → IsPolynomialRingsExistsPred118 I R β κ) →
  let U := fun j => Λ.U I.c₀ (R.pt j (IsAbsEqPred26 γ.1 (β u₀)).1)
  (I.t → ∃ g, MatrixLinearNs100 Λ U O g) ∧ (CoreArithmeticNs170 Λ v v' (β u₀).2 U O I.t → lam R l v v' κ M γ I.t)
def IsArtinGaloisEqPred1822 : Prop := IsMvpolyPolyIdealExistsPred162 → IsPolynomialRingsExistsPred364 → IsPolynomialRingsExistsPred442 → IsPolynomialRingsEqPred1450 → IsPolynomialRingsExistsPred454 → IsMvpolyPolyPrimeEqPred2 → CombinatoricsGraphNs804 → IsPrimeNeZeroPred16 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyFinrankIffPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyValIffPred4 → MatrixLinearNs2372.ComplexAnalyticNs108.NcardStruct14 →
  MatrixLinearNs2372.ComplexAnalyticNs108.DisjointNcardStruct → ComplexAnalyticNs6.MatrixZmodStruct → CanonicalHeights
def IsArtinGaloisEqPred2000 : Prop := MatrixLinearNs2372.CurveReduction.IsMvpolyPolyAbsExistsPred14 → MatrixLinearNs2372.CurveReduction.IsMvpolyPolyFinrankExistsPred16 → MatrixLinearNs2372.CurveReduction.PolynomialRingsStruct424 → MatrixLinearNs2372.ComplexAnalyticNs108.MvpolyPolyStruct108 → MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78 → MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred → MatrixLinearNs2372.ComplexAnalyticNs108.IsPrimeValNormExistsPred → ArtinGaloisStruct128 → IsPolynomialRingsEqPred1450 → CanonicalHeights → IsFinrankPrimeValExistsPred
def IsPolynomialRingsLtPred34 (C : D.LinearRecurrenceNs6) : Prop := ∀ σ y u U N v, C.SchemesCurvesNs244 σ y y u → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N v → ∀ M, 0 < M → MatrixLinearNs774 M (u M * v) (v * u M)
def IsPolynomialRingsEqPred312 : Prop := F.MatrixLinearNs992 → IsFinrankExistsPred106 → IsMatrixLinearEqPred1402 → ∀ (S : WittSubspaceNs1120) D, IsPolynomialRingsLtPred34 (S.C D)
open Classical in
def TensorLiouvilleNs18 : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, IsPolynomialRingsLtPred34 C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : CoreArithmeticNs30 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), CoreArithmeticNs786 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → ArtinGaloisNs1958 I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → IsArtinGaloisPropPred134 I ζ m₀ c P x y v 𝒬 w
def IsPolynomialRingsEqPred400 : Prop := IsPolynomialRingsExistsPred170 → IsMvpolyPolyExistsPred98 → ConvexMeasureStruct12 → ArtinGaloisStruct128 → IsIdealExistsPred12 → IsMvpolyPolyCoeffEqZeroPred8 → N.IsValProdExistsPred2 → TensorLiouvilleNs18
def MatrixLinearNs812 (t : Bool) : Prop := IsWittSubspacePropPred38 fun D C ζ => ∀ m₀, IsPolynomialRingsLtPred34 C → ∃ m c : ℕ, ∀ y (k : AlgClosureLoc10) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.ArtinGaloisNs846 k y →
  C.PolynomialRingsNs56 k y η → IsComplexAnalyticMemPred8 D U y → D.MatrixLinearNs80 U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (ArtinGaloisNs2700 C y O ↔ ¬ t) ∧ (t → ∃ σ, ArtinGaloisNs1728 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_step_hyp_33918 ∈ ℱ,
    ∃ (I : CoreArithmeticNs30 C m) (x : _) (k' : AlgClosureLoc10) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ ArtinGaloisNs1958 I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ IsArtinGaloisPropPred134 I ζ m₀ c P' x y' v h_step_hyp_33918 w
def IsPolynomialRingsEqPred64 : Prop := IsPolynomialRingsExistsPred170 → ConvexMeasureStruct12 → MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68 → MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct → MatrixLinearNs812 true
def IsMatrixLinearEqPred1704 : Prop := IsPolynomialRingsExistsPred142 → IsMvpolyPolyExistsPred210 → IsArtinGaloisExistsPred304 → TensorLiouvilleNs18 → MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankExistsPred134 → MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct → MatrixLinearNs812 false
def IsPolynomialRingsEqPred322 : Prop := F.MatrixLinearNs992 → MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred → IsFinrankPrimeValExistsPred → MatrixLinearNs812 true → MatrixLinearNs812 false → ∀ S : WittSubspaceNs1120, (∀ D, IsPolynomialRingsLtPred34 (S.C D)) → IsFinrankSubmoduleAbsExistsPred S → IsPolynomialRingsEqPred S → IsLogHeightFinrankLogExistsPred2 S
end PureShimura.H
