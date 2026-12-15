import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsPrimeValLtPred : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ absDef_314 g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : AbelianHeightsNs14 g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → CoreArithmeticNs3170 O.valuation l (fun x => s * coreArithmeticDef_854 (2 * l) τ x) →
  PolynomialRingsRingNs 32 a → PolynomialRingsRingNs 32 b → TensorLiouvilleNs68 (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  TensorLiouvilleNs68 (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * coreArithmeticDef_854 (2 * l) τ (a *ᵥ x) - κ * (s * coreArithmeticDef_854 (2 * l) τ (b *ᵥ x))) < 1) →
  TensorLiouvilleNs68 (32 * l) a b ∨ TensorLiouvilleNs68 (32 * l) a (-b)
def IsArtinGaloisLtPred84 : Prop := ∀ g σ (τ : ArtinGaloisNs1088 g) u (𝔥 : Lie g) N₀ v, SchemesCurvesNs244 σ τ τ u → PolynomialRingsRingNs 4 (u 4) → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : AbelianHeightsNs14 g ℤ, TensorLiouvilleNs68 N (u N * A) (B * u N) → TensorLiouvilleNs68 N (u N * matrix_linear_exists_lem_20 v A) (matrix_linear_exists_lem_20 v B * u N)
def IsPrimeValExistsPred6 : Prop := ∀ g M m, ConvexMeasureSitesNs g M → ∀ (I : CoreArithmeticNs30 g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  ArtinGaloisNs1958 I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → ArtinGaloisNs1728 O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → CoreArithmeticNs3660 l v v' (S I.ζ) (S I.z) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') O (.inl a : SchemesCurvesNs588 g M)
def IsPrimeValExistsPred18 : Prop := ∀ g M, ConvexMeasureSitesNs g M → ∀ (c₀ : MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ ArtinGaloisNs2240 l v N ∧ ∀ a η D j, PolynomialRingsNs1906 l z (subsetEqualIndicator l c₀ τ) O a η D j → IsAbsExistsPred382 l N s a D j
def IsMvpolyPolyPrimeNeZeroPred16 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.ConvexMeasureSitesNs2 I c₀ l ξ → G.IsArtinGaloisEqPred476 c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  CoreArithmeticNs3660 l v v' (S I.ζ) (S I.z) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') w t → CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → IsArtinGaloisPropPred116 T (G.K T ξ) ev w O → (t.isLeft → IsArtinGaloisExistsPred496 (ξ I.ζ) G.U G.U' O) →
  CoreArithmeticNs170 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def IsValExistsPred78 : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (CoreArithmeticNs98 T) L) [FiniteDimensional (CoreArithmeticNs98 T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), ArtinGaloisNs80 S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T →
  CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, O.valuation (σ (ξ i₀)) < 1 → IsArtinGaloisPropPred116 T E ev w (mvpoly_poly_coeff_ne_zero_lem O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def IsPrimeValNormExistsPred : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def IsFinrankLogAbsExistsPred : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  ArtinGaloisNs80 S X Z T ξ ev N → 1 ≤ B → CoreArithmeticNs1650 T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def IsMvpolyPolyTotDegExistsPred32 : Prop := ∃ c : ℕ, ∀ Y CoreArithmeticNs1070 : ℕ, 2 ≤ Y → 0 < CoreArithmeticNs1070 → CoreArithmeticNs1070 ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ CoreArithmeticNs1070
def IsTotDegExistsPred4 : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def IsDiscrPrimeValExistsPred : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs1728 O σ ∧ ∃ a ∈ k, σ a ≠ a
def IsArtinGaloisExistsPred68 : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → ArtinGaloisNs1728 O σ →
  ∃ σ', ArtinGaloisNs1728 O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def IsFinrankExistsPred134 : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def FinrankCardStruct : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def IsArtinGaloisEqPred1822 : Prop := IsMvpolyPolyIdealExistsPred162 → IsPolynomialRingsExistsPred364 → IsPolynomialRingsExistsPred442 → IsPolynomialRingsExistsPred418 → IsPolynomialRingsExistsPred454 → MatrixLinearStruct122 → IsMvpolyPolyFinrankIffPred2 → PolynomialRingsStruct390 → IsMvpolyPolyValIffPred4 → IsArtinGaloisExistsPred578 → IsMvpolyPolyPrimeEqPred2 → IsPolynomialRingsLtPred112 → CombinatoricsGraphNs804 → NcardStruct14 → DisjointNcardStruct →
  IsPolynomialRingsExistsPred286 → IsValIffPred16 → IsPrimeNeZeroPred16 → MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.IsComplexAnalyticEqPred162 → MatrixLinearNs1428.MatrixZmodStruct → CanonicalHeights
def IsArtinGaloisEqPred2000 : Prop := CurveReduction.IsMvpolyPolyAbsExistsPred14 → CurveReduction.IsMvpolyPolyFinrankExistsPred16 → CurveReduction.PolynomialRingsStruct424 → IsPolynomialRingsExistsPred160 → CanonicalHeights → IsPolynomialRingsExistsPred418 → IsArtinGaloisExistsPred578 → IsMvpolyPolyPrimeNeZeroPred16 → IsValExistsPred78 → IsFinrankLogAbsExistsPred → IsPrimeValNormExistsPred → IsMvpolyPolyTotDegExistsPred32 → IsFinrankPrimeValExistsPred
def IsArtinGaloisEqPred1830 : Prop := IsFinrankPrimeValExistsPred → IsPrimeValExistsPred6 → IsPrimeValExistsPred18 → IsArtinGaloisExistsPred68 → IsFinrankExistsPred134 → FinrankCardStruct → MatrixLinearNs2180 → MatrixLinearNs992 → IsCoreArithmeticLtPred76 → IsLogHeightFinrankLogExistsPred2
def IsArtinGaloisEqPred492 : Prop := IsArtinGaloisIffPred76 → IsArtinGaloisExistsPred268 → MatrixLinearNs1854.IsPolynomialRingsEqPred → IsLogHeightDiscrFinrankExistsPred30 → IsTotDegExistsPred4 → IsDiscrPrimeValExistsPred → IsLogHeightFinrankLogExistsPred2 → MatrixLinearNs790.PolynomialRingsNs2176 → PolynomialRingsNs1912 → MatrixLinearNs1854.ComplexAnalyticNs108
end MatrixLinearNs2372.ComplexAnalyticNs108
