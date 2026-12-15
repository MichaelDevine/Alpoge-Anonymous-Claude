import Proofs.ConvexMeasure.AMatrixLinearEq
import Proofs.ConvexMeasure.ACoreArithmeticNs146

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

structure MatrixLinearNs1734 (A : ArtinGaloisNs1916) {ι κ : Type} [Fintype κ] (p : Ideal (CoreArithmeticNs226 ι)) (d : ℕ) (S : ℕ → κ → CoreArithmeticNs226 ι) (η : (ι → ℂ) → ℝ) (g : CoreArithmeticNs226 ι) (c : ℝ) : Prop where
  two : 2 ≤ d ∧ g ∉ p
  sub : ∀ l, Sub (coreArithmeticDef_62 p (S 0) ^ d ^ l) (coreArithmeticDef_62 p (S l)) ∧ coreArithmeticDef_62 p (S l) ≤ coreArithmeticDef_62 p (S 0) ^ d ^ l
  ht : ∀ x ∈ IsMvpolyPolyIdealLePred6 p, eval x g ≠ 0 → 0 ≤ η x ∧ ∀ l, ev (S l) x ≠ 0 ∧ |A.h (ev (S l) x) - d ^ l * η x| ≤ c
def MatrixLinearStruct144 : Prop := ∀ (A : ArtinGaloisNs1916) (ι I : Type) [Fintype ι] [Fintype I] d (C : I → ArtinGaloisNs2926 d) (s : ∀ i, (C i).κ → CoreArithmeticNs226 ι),
  (∀ (τ : MatrixLinearNs34) l z k, ev (absDef_436 τ (sum_iff_lem_44 C s l)) z k = ∏ i, (ev (absDef_436 τ (C i).F))^[l] (ev (absDef_436 τ (s i)) z) (k i)) ∧ ∀ p : Ideal (CoreArithmeticNs226 ι), p.IsPrime → ArtinGaloisNs2186 p C s →
    let η := fun x => ∑ i, complexAnalyticDef_2 A (C i) (ev (s i) x); ∃ g c, MatrixLinearNs1734 A p d (sum_iff_lem_44 C s) η g c ∧ ∀ p' : Ideal (CoreArithmeticNs226 ι), p ≤ p' → g ∉ p' → matrix_linear_le_lem_2338 A p' C s = gen p' ⊓ comap η (𝓝 0)
def IsPolynomialRingsEqPred1014 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IdealFinrankPrimeStruct → IsFinrankExistsPred134 → MatrixLinearStruct144 → IsFinrankEqPred8 → IsMvpolyPolyMatrixEventuallyPred
def ContClosedLogStruct : Prop := ∀ (κ : Type) [Fintype κ] d (F : κ → CoreArithmeticNs226 κ) (K : Set (κ → ℂ)), 2 ≤ d → (∀ k, (F k).IsHomogeneous d) → IsClosed K → (∀ x ∈ K, ev F x ∈ K ∧ (ev F x = 0 → x = 0) ∧ ∀ c : ℂ, c • x ∈ K) →
  ContinuousOn (matrixLinearDef_1292 F d) (K \ {0}) ∧ ∃ c : NNReal, ∀ l, LipschitzOnWith (c ^ l) (fun x => ‖(ev F)^[l] x‖⁻¹ • (ev F)^[l] x) (K ∩ Metric.sphere 0 1) ∧
    ∀ x ∈ K, x ≠ 0 → |Real.log ‖(ev F)^[l] x‖ - d ^ l * matrixLinearDef_1292 F d x| ≤ c ∧ matrixLinearDef_1292 F d (ev F x) = d * matrixLinearDef_1292 F d x ∧ ∀ a : ℂ, a ≠ 0 → matrixLinearDef_1292 F d (a • x) = matrixLinearDef_1292 F d x + Real.log ‖a‖
abbrev MatrixLinearNs2108 (r : ℕ) (κ : Type) (l : ℕ) := Fin (r + 1) → κ → Fin (2 ^ l ^ 2) × Fin (2 ^ l ^ 2)
def IsPolynomialRingsPropPred24 (P : ∀ (_ : ArtinGaloisNs1916) {ι κ : Type} [Fintype ι] [Fintype κ], Ideal (CoreArithmeticNs226 ι) → ℕ → ℕ → (ℕ → κ → CoreArithmeticNs226 ι) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  ∀ (A : ArtinGaloisNs1916) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (CoreArithmeticNs226 ι)) r d (S : ℕ → κ → CoreArithmeticNs226 ι) η g c, ConvexMeasureNs106 p r → MatrixLinearNs1734 A p d S η g c → ContainsSpecialLinear p (S 0) → P A p r d S η
def IsConvexMeasureExistsPred120 : Prop := IsPolynomialRingsPropPred24 fun _ _ _ _ _ p r d S _ => (∀ j, ContainsSpecialLinear p (S j) ∧ ∀ δ, CombinatoricsGraphNs838 (coreArithmeticDef_62 p (S 0)) r δ → CombinatoricsGraphNs838 (coreArithmeticDef_62 p (S j)) r (d ^ (j * r) * δ)) ∧
  ∀ B : MatrixLinearNs1520 p, B.FG → ∃ u > 0, ∀ j, Sub (B ^ d ^ j) (coreArithmeticDef_62 p (S j) ^ u)
def MeasurableTendstoTotDegStruct : Prop := (∀ (ι : Type) [Fintype ι] u, ∃ (f : Fin 2 → CoreArithmeticNs226 ι) (c : MatrixLinearNs34 → Fin 2), Measurable c ∧ (∀ k, (f k).totalDegree ≤ 1) ∧
    ∀ (b : ℕ) (t : NNRat) τ, ConvexMeasureDynNs.at ⟨1, ![f (c τ)], ![b + 1], t⟩ τ = core_arithmetic_le_lem_36 u b t) ∧ (∀ S T, CoreArithmeticNs140 S → CoreArithmeticNs140 T → CoreArithmeticNs140 (S ∪ T)) ∧ (∀ S T, S ⊆ T → CoreArithmeticNs140 T → CoreArithmeticNs140 S) ∧
  ∀ (a : ℕ → ℝ) c, (∀ n, a n ∈ Set.Icc 0 c) → (∀ δ > 0, CoreArithmeticNs140 {n | δ < a n}) → Tendsto (integrable_integral_eq_of_tendsto_lem · a) atTop (𝓝 0)
def IsIdealNormExistsPred : Prop := (∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (CoreArithmeticNs226 ι)) (s : κ → CoreArithmeticNs226 ι) (q : κ' → CoreArithmeticNs226 ι) n (τ : MatrixLinearNs34), coreArithmeticDef_62 p s ^ (n + 1) ≤ coreArithmeticDef_62 p q * coreArithmeticDef_62 p s ^ n →
    ∃ c : ℝ, ∀ z ∈ IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p), ‖ev (absDef_436 τ s) z‖ ≤ c * ‖ev (absDef_436 τ q) z‖) ∧ ∀ (X I : Type) [MetricSpace X] [Fintype I] (μ : I → Type) [∀ i, Fintype (μ i)] (D : Set X)
  (γ : ∀ i, X → μ i → ℂ) (L : NNReal), let Γ := fun x (k : ∀ i, μ i) => ∏ i, γ i x (k i)
    (∀ x, ‖Γ x‖ = ∏ i, ‖γ i x‖) ∧ ((∀ i, LipschitzOnWith L (fun x => ‖γ i x‖⁻¹ • γ i x) D) → LipschitzOnWith (Fintype.card I * L) (fun x => ‖Γ x‖⁻¹ • Γ x) D)
def IsConvexMeasureExistsPred164 : Prop := IsPolynomialRingsPropPred24 fun A ι κ _ _ p r d S η => ∀ δ (ν : Measure (Fin r → ℂ)) c, (gen p ⊓ comap η (𝓝 0)).NeBot → CombinatoricsGraphNs838 (coreArithmeticDef_62 p (S 0)) r δ → ConvexMeasureNs1340 ν c → ∃ b : ℝ, ∀ l (a : MatrixLinearNs2108 r κ l),
  ∃ (ζ : Fin (r + 1) → κ → ℂ) (m : MatrixLinearNs1814 ι), let q := fun i => ∑ k, (8 * Fintype.card κ * (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) + ζ i k) • S l k
    (∀ i k, IsOfFinOrder (ζ i k)) ∧ ContainsSpecialLinear p q ∧ (∃ n, coreArithmeticDef_62 p (S l) ^ (n + 1) ≤ coreArithmeticDef_62 p q * coreArithmeticDef_62 p (S l) ^ n) ∧ (∀ τ, IsMeasurableNcardIntegralEqPred (mvpolyPolyIdealDef_84 τ p) (absDef_436 τ q) ν (d ^ (l * r) * δ) (m τ) ∧
      ∀ g ∉ mvpolyPolyIdealDef_84 τ p, m τ {z | eval z g = 0} = 0) ∧
      ∀ j ≤ l, IsIdealSumIdealFrequentlyPred A p (S j) (b + b * l ^ 2 * d ^ j / d ^ l) m
def SchemesCurvesNs410 {ι : Type} (m : ℕ → Measure (ι → ℂ)) (μ : Measure (ι → ℂ)) : Prop := ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))
def ContMeasurableClosedStruct : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ → Measure (ι → ℂ)) μ (φ : (ι → ℂ) → ℝ) (Z : Set (ι → ℂ)), (∀ l, IsProbabilityMeasure (m l)) → IsProbabilityMeasure μ → SchemesCurvesNs410 m μ → IsClosed Z →
  ((∀ l, m l Zᶜ = 0) → μ Zᶜ = 0) ∧ (μ Z = 0 → Measurable φ → (∃ c, ∀ z, |φ z| ≤ c) → ContinuousOn φ Zᶜ → Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ)))
def IsLogSqrtAbsExistsPred : Prop := IsPolynomialRingsPropPred24 fun A ι _ _ _ p _ d S _ => (∀ ψ : ConvexMeasureDynNs ι, ∃ c : ℝ, ∀ j η m m', IsIdealSumIdealFrequentlyPred A p (S j) η m → IsIdealSumIdealFrequentlyPred A p (S j) η m' →
    ∫ τ, |∫ z, ψ.at τ z ∂m τ - ∫ z, ψ.at τ z ∂m' τ| ∂A.P ≤ c * Real.sqrt (η / d ^ j)) ∧
  ∀ f : CoreArithmeticNs226 ι, ∃ c : ℝ, ∀ η m (b : ℕ), IsIdealSumIdealFrequentlyPred A p (S 0) η m → (∫ τ, ∫ z, ConvexMeasureDynNs.at ⟨1, ![f], ![b + 1], 1⟩ τ z ∂m τ ∂A.P) * Real.log (b + 1) ≤ c * (η + 1)
def MeasurableStruct12 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Type) [∀ l, Fintype (B l)] (a₀ : ∀ l, B l)
  (m : ∀ l, B l → Ω → Measure (ι → ℂ)) (ε : ℕ → ℝ), Summable ε → (∀ l a ω, IsProbabilityMeasure (m l a ω)) → let I := fun l a u b t ω => ∫ z, core_arithmetic_le_lem_36 u b t z ∂m l a ω
  (∀ u b t, ∃ c : ℝ, ∀ l a, AEMeasurable (I l a u b t) P ∧ ∀ a', ∫ ω, |I l a u b t ω - I (l + 1) a' u b t ω| ∂P ≤ c * ε l) →
  (∀ u, ∃ c : ℝ, ∀ l a b, (∫ ω, I l a u b 1 ω ∂P) * Real.log (b + 1) ≤ c) → ∀ᵐ ω ∂P, ∃ μ, IsProbabilityMeasure μ ∧ SchemesCurvesNs410 (fun l => m l (a₀ l) ω) μ ∧
    ∀ G : ∀ l, Set (B l), (∀ᶠ l in atTop, Fintype.card (B l) ≤ 2 * (G l).ncard) → ∃ a : ∀ l, B l, (∀ᶠ l in atTop, a l ∈ G l) ∧ SchemesCurvesNs410 (fun l => m l (a l) ω) μ
def IsAbsEqZeroPred30 : Prop := ConvexMeasureStruct96 fun ι _ p _ => ∀ (A : ArtinGaloisNs1916) (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι) η (m : ℕ → MatrixLinearNs1814 ι) (μ : MatrixLinearNs1814 ι), ContainsSpecialLinear p s → (∀ l, IsIdealSumIdealFrequentlyPred A p s η (m l)) →
  (∀ᵐ τ ∂A.P, IsProbabilityMeasure (μ τ) ∧ SchemesCurvesNs410 (m · τ) (μ τ) ∧ ∀ g ∉ mvpolyPolyIdealDef_84 τ p, m 0 τ {z | eval z g = 0} = 0) →
    IsIdealSumIdealFrequentlyPred A p s η μ ∧ ∀ᵐ τ ∂A.P, ∀ g ∉ mvpolyPolyIdealDef_84 τ p, μ τ {z | eval z g = 0} = 0
def IsMeasurableAbsExistsPred : Prop := IsPolynomialRingsPropPred24 fun A ι _ _ _ p _ _ S η => ∀ c μ, (∀ j, IsIdealSumIdealFrequentlyPred A p (S j) c μ) → ∀ (ψ : ConvexMeasureDynNs ι), ∀ δ > 0, ∃ (ρ : ℕ) (β : Fin ρ → CoreArithmeticNs226 ι) (g : CoreArithmeticNs226 ι), g ∉ p ∧ CoreArithmeticNs146 β (IsMvpolyPolyIdealLePred6 p) ∧
  ∃ ε > 0, ∀ χ, Measurable χ → (∀ τ, |χ τ| ≤ 1) → ∀ T, CoreArithmeticNs146 β T → (∀ x ∈ T, x ∈ IsMvpolyPolyIdealLePred6 p ∧ eval x g ≠ 0 ∧ η x < ε) → ∃ x ∈ T, abelian_heights_eq_lem_3072 A μ χ ψ x ≤ δ
def IsCompactTendstoLogEventuallyPred : Prop := IsCompactNcardNormExistsPred → ∀ r (κ : Type) [Fintype κ] d (D : Set (Fin r → ℂ)) (γ : ℕ → (Fin r → ℂ) → κ → ℂ) (u : (Fin r → ℂ) → ℝ) (c : NNReal) (i : ℂ), 2 ≤ d → IsCompact D → i ^ 2 = -1 →
  (∀ l, LipschitzOnWith (c ^ (l + 1)) (fun z => ‖γ l z‖⁻¹ • γ l z) D ∧ ∀ z ∈ D, γ l z ≠ 0 ∧ |Real.log ‖γ l z‖ - (d : ℕ) ^ l * u z| ≤ c) →
  ∃ G : ∀ l, Set (MatrixLinearNs2108 r κ l), (∀ᶠ l in atTop, Fintype.card (MatrixLinearNs2108 r κ l) ≤ 2 * (G l).ncard) ∧ ∀ (a : ∀ l, MatrixLinearNs2108 r κ l) (ζ : ℕ → Fin (r + 1) → κ → ℂ), (∀ᶠ l in atTop, a l ∈ G l) → (∀ l j k, ‖ζ l j k‖ = 1) →
    TendstoUniformlyOn (fun l z => Real.log ‖fun j => ∑ k, (8 * Fintype.card κ * (((a l j k).1 : ℕ) + ((a l j k).2 : ℕ) * i) + ζ l j k) * γ l z k‖ / d ^ l) u atTop D
def IsConvexMeasureEqPred226 : Prop := IdealClosedMatrixStruct → IdealFinrankPrimeStruct → IsConvexMeasureExistsPred120 → MeasurableTendstoTotDegStruct → IsIdealNormExistsPred → IsConvexMeasureIffPred22 → IsCompactNcardNormExistsPred → MatrixLinearStruct144 → ContClosedLogStruct → IsConvexMeasureExistsPred164 → IsLogSqrtAbsExistsPred → MeasurableStruct12 → IsAbsEqZeroPred30 → IsMeasurableAbsExistsPred → IsCompactTendstoLogEventuallyPred → MatrixLinearNs2462
def IsConvexMeasureEqPred182 : Prop := IdealClosedMatrixStruct → MeasurableTendstoTotDegStruct → TendstoIntegralStruct → IsTendstoEventuallyPred2
def IsConvexMeasureEqPred120 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → IsIdealPrimeSumFrequentlyPred
def MeasurableIntegralStruct2 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → Ω → Measure (ι → ℂ)) (μ : Ω → Measure (ι → ℂ)) (S : Set ℕ)
  (D : ℕ → Ω → ℝ≥0∞) (B : ℝ), (∀ n ω, IsProbabilityMeasure (m n ω)) → (∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) → CoreArithmeticNs140 Sᶜ → (∀ n, AEMeasurable (D n) P ∧ ∫⁻ ω, D n ω ∂P ≤ .ofReal B) →
  (∀ u b t, let e := fun n ω => |∫ z, core_arithmetic_le_lem_36 u b t z ∂m n ω - ∫ z, core_arithmetic_le_lem_36 u b t z ∂μ ω|; (∀ n ∈ S, AEMeasurable (e n) P) ∧ ∀ δ > 0, CoreArithmeticNs140 {n ∈ S | δ < ∫ ω, e n ω ∂P}) →
  ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, integrable_integral_eq_of_tendsto_lem (N j) (fun n => (D n ω).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => integrable_integral_eq_of_tendsto_lem (N j) fun n => |∫ z, φ z ∂m n ω - ∫ z, φ z ∂μ ω|) atTop (𝓝 0)
def IsConvexMeasureEqPred46 : Prop := IdealClosedMatrixStruct → MeasurableTendstoTotDegStruct → IsIntegrableMatrixLogNeZeroPred → ComplexAnalyticNs108 → IdealFinrankPrimeStruct → MatrixLinearStruct144 → IsTendstoEventuallyPred2 → IsMeasurableAbsExistsPred → IsIdealPrimeSumFrequentlyPred → MeasurableIntegralStruct2 → IsAbsExistsPred366

def IsConvexMeasureNeZeroPred (P : ∀ (_ : ArtinGaloisNs1916) {I Ω : Type} [Fintype I] [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → ArtinGaloisNs2926 d), (∀ i, (C i).κ → Ω) → Prop) : Prop :=
  ∀ (A : ArtinGaloisNs1916) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → ArtinGaloisNs2926 d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d → (∀ i, y i ≠ 0 ∧ (C i).J ≤ ArtinGaloisNs3042.polyIdealPrimeDef ℂ (y i)) → P A C y
def IsPolynomialRingsExistsPred170 : Prop := IsConvexMeasureNeZeroPred fun A _ Ω _ _ _ _ C y => ∀ (ι : Type) [Fintype ι] (x : ι → Ω) (s : ∀ i, (C i).κ → CoreArithmeticNs226 ι) (c : _ → Ω), (∀ i, c i ≠ 0 ∧ (fun k => aeval x (s i k)) = c i • y i) →
  ArtinGaloisNs2186 (ArtinGaloisNs3042.polyIdealPrimeDef ℂ x) C s ∧ ((matrix_linear_le_lem_2338 A (ArtinGaloisNs3042.polyIdealPrimeDef ℂ x) C s).NeBot ↔ ConvexMeasurePermNs A C y)
def IsPolynomialRingsExistsPred34 : Prop := ConvexMeasureStruct96 fun ι _ p _ => ∀ A : ArtinGaloisNs1916, ∃ c, ∃ᶠ x in gen p, A.h (ev (mvpolyPolyIdealDef_66 ι) x) ≤ c
def ConvexMeasureStruct12 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (y : κ → Ω),
  ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (Set.range x ∪ Set.range y) = ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (Set.range x) + ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (Set.range y) → ∀ (S : Set (ι → ℂ)) (T : Set (κ → ℂ)), (∃ᶠ a in gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ x), a ∈ S) → (∃ᶠ b in gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y), b ∈ T) →
    ∃ᶠ z in gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ (Sum.elim x y)), z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T
def IsConvexMeasureEqPred160 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → ComplexAnalyticNs108 → submoduleMatrixDef → MatrixLinearNs1186 → IsFinrankExistsPred134 → IsConvexMeasureExistsPred150 → IdealFinrankPrimeStruct → IsMvpolyPolyMatrixEventuallyPred → IsPolynomialRingsExistsPred170 → IsPolynomialRingsExistsPred34 → ConvexMeasureStruct12 → IsConvexMeasureNeZeroPred2
end PolynomialRingsNs2250.A
