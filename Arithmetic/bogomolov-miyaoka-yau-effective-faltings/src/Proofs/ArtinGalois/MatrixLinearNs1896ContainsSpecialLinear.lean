import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def ContainsSpecialLinear : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t _ B => ∀ P, 0 < B P P → 0 < B (convex_measure_eq_lem_120 K t) P → EffectiveForm L Ω P

def WittSubspaceLawsNs2 : Prop := IsArtinGaloisPropPred96 fun _ _ K _ _ _ _ _ t _ B => ∀ D, B (convex_measure_eq_lem_120 K t) D = 0 → B D D ≤ 0

def IsSubmoduleIffPred2 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => ∀ (W W' : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] [AddCommGroup W'] [Module K W'] (G : Finset W) (A' : Submodule K W) (π : W →ₗ[K] W'),
  ∃ (G' : Finset W') (E : ArtinGaloisNs28 K), (Submodule.span K (G : Set W) = ⊤ → Submodule.span K (G' : Set W') = A'.map π) ∧
    ∀ A, ∀ w ∈ A', ∀ M, A' ⊓ LinearMap.ker π ≤ A → A ≤ A' →
      (CoreArithmeticNs24 L Ω G A w M ↔ CoreArithmeticNs24 L Ω G' (A.map π) (π w) (M + E))

def MatrixLinearNs1654 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w w' : W) (M₁ M₂ N₁ N₂ : ArtinGaloisNs28 K), CoreArithmeticNs24 L Ω G A w M₁ →
  CoreArithmeticNs24 L Ω G (A ⊔ K ∙ w) w' M₂ → CoreArithmeticNs24 L Ω G A w' N₁ → CoreArithmeticNs24 L Ω G (A ⊔ K ∙ w') w N₂ →
    CombinatoricsGraphNs772 L Ω (M₁ + M₂) (N₁ + N₂) ∧ B M₁ M₁ + B M₂ M₂ = B N₁ N₁ + B N₂ N₂

def IsSubmoduleExistsPred12 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (D : ArtinGaloisNs28 K), Submodule.span K (G : Set W) = ⊤ → ∃ c ch, ConvexMeasureGenNs L Ω B G D c ch

def IsSubmodulePropPred12 (p : ∀ (L Ω K W : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W]
    [Module K W], Ω → K → (ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) → Finset W → ArtinGaloisNs28 K → (Submodule K W → ArtinGaloisNs28 K) →
    (Submodule K W → ℝ) → Prop) : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => ∀ (W : Type) [AddCommGroup W]
  [Module K W] [Module.Finite K W] (G : Finset W) D c ch, ConvexMeasureGenNs L Ω B G D c ch → p L Ω K W t x B G D c ch

def CoreArithmeticNs102 : Prop := IsSubmodulePropPred12 fun L Ω K W _ _ _ _ _ _ _ _ _ B _ _ c ch => ∀ A A' : Submodule K W, A ≤ A' →
  ∃ (r : ℕ) (G' : Finset (Fin r → K)) (D' : ArtinGaloisNs28 K) (j : Submodule K (Fin r → K) → Submodule K W),
    ConvexMeasureGenNs L Ω B G' D' (fun C => c (j C) - c A) (fun C => ch (j C) - ch A) ∧ j ⊤ = A' ∧
    ∀ C, A ≤ j C ∧ j C ≤ A' ∧ finrank K (j C) = finrank K A + finrank K C

def IsSumIffPred18 : Prop := IsSubmodulePropPred12 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c ch => ∀ (ρ : ℕ) (o : artinGaloisDef_192 (Fin ρ))
  (e : Basis (Fin ρ) K W) M, (∀ i j, ArtinGaloisNormNs2 o i j ↔ i < j) → Chain2 L Ω o G e M →
    PolynomialRingsChainNs4 L Ω (c ⊤) (∑ i, (M i - D)) ∧ ch ⊤ = ∑ i, B (M i - D) (M i - D)

def CoreArithmeticNs32 : Prop := ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Submodule K W → W → Prop), (∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) → ∀ ρ, finrank K W = ρ →
    ∃ e : Basis (Fin ρ) K W, ∀ i, p (.span K (e '' {j | j < i})) (e i)

def ArtinGaloisNs658 : Prop := IsArtinGaloisPropPred96 fun _ Ω K _ _ _ _ _ t x B => ∀ (D : ArtinGaloisNs28 K) (l : ArtinGaloisDefsNs6 Ω x → ℝ≥0),
  (∀ (p : ArtinGaloisDefsNs6 Ω x) u, p.1.valuationSubring.valuation u = matrix_linear_le_lem_4 D p.1.valuationSubring → p.1 u = l p) →
    B (convex_measure_eq_lem_120 K t) D = -integrable_integral_eq_of_tendsto_lem fun p => matrixLinearDef_900 (l p)

def ArtinGaloisNs1996 : Prop := IsSubmodulePropPred12 fun _ Ω K W _ _ _ _ _ _ _ t x B G D c _ => ∀ A : Submodule K W,
  B (convex_measure_eq_lem_120 K t) (c A) + finrank K A * B (convex_measure_eq_lem_120 K t) D = submoduleDef_78 (fun p : ArtinGaloisDefsNs6 Ω x => expDef_2 p.1 (G : Set W)) A

def ConvexMeasurePermNs : Prop := IsSubmodulePropPred12 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c _ => (∃ C : ℝ, ∀ A, B (convex_measure_eq_lem_120 K t) (c A) ≤ C) ∧
  ∀ A : Submodule K W, A ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ w, w ∉ A ∧
    B (convex_measure_eq_lem_120 K t) (c ⊤ - c A) ≤ artinGaloisDef_56 A ⊤ * (B (convex_measure_eq_lem_120 K t) (c (A ⊔ K ∙ w) - c A) + ε)

def IsCardSumExistsPred16 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => IsArtinGaloisPropPred44 L Ω K fun _ σ _ _ _ _ G e M => ∀ (μ : ArtinGaloisNs28 K)
  (δ T : ℚ), ∑ i, M i = (Fintype.card σ : ℚ) • μ → (∀ i, 0 < B (convex_measure_eq_lem_120 K t) (M i - μ) + δ) → 0 ≤ δ → 0 ≤ T →
    2 * Fintype.card σ * (Fintype.card σ + 1) * δ * T < ∑ i, B (M i - μ) (M i - μ) → ∃ m : ℕ, 0 < m ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → IsCoreArithmeticExistsPred16 G e m ((m : ℚ) • (δ • core_arithmetic_eq_lem_154 K ({1, x} : Finset K) - T • convex_measure_eq_lem_120 K t - μ)) V φ

def IsFinrankSubmoduleLePred6 : Prop := IsSubmodulePropPred12 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c ch => (∀ A : Submodule K W,
  finrank K W * B (convex_measure_eq_lem_120 K t) (c A) ≤ finrank K A * B (convex_measure_eq_lem_120 K t) (c ⊤)) → finrank K W * ch ⊤ ≤ B (c ⊤) (c ⊤)

def Count2 : Prop := ∀ a b c u v C : ℝ, 0 < 3 * a + c → 0 < u → v < u → ∃ m k : ℕ, 0 < m ∧ k ≤ m ∧ ∃ s : ℝ,
  (s = 1 ∨ s = -1) ∧ (∀ j : ℕ, j ≤ k → C ≤ s * m * u + (2 * j - m) * v) ∧ C * (m + 1) * (k + 1) <
    ∑ j ∈ Finset.range (k + 1), (m ^ 2 * a + 2 * s * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c)

def IsArtinGaloisExistsPred422 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : artinGaloisDef_192 (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, ArtinGaloisNormNs2 o 0 1 → Chain2 L Ω o G e M → ∀ X,
  0 < B (convex_measure_eq_lem_120 K t) X → B (convex_measure_eq_lem_120 K t) (M 1 - M 0) < 2 * B (convex_measure_eq_lem_120 K t) X → 0 < 12 * B X X + B (M 1 - M 0) (M 1 - M 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ X', (X' = X ∨ X' = -X) ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → IsCoreArithmeticExistsPred16 G e m ((m : ℚ) • (X' - (1 / 2 : ℚ) • (M 0 + M 1))) V φ

def IsFinrankSubmoduleSumExistsPred2 : Prop := IsSubmodulePropPred12 fun L Ω K W _ _ _ _ _ _ _ t _ B _ _ c ch => ∀ X, finrank K W = 2 → 0 < B (convex_measure_eq_lem_120 K t) X →
  B (c ⊤) (c ⊤) - 2 * ch ⊤ < 12 * B X X → ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, finrank K (l i) = 1) ∧
    (EffectiveForm L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X)) ∨
      EffectiveForm L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ + X)))

def IsFinrankSubmoduleLePred2 : Prop := IsSubmodulePropPred12 fun L Ω K W _ _ _ _ _ _ _ t x B G D c _ => CoreArithmeticNs198 L t x G D → ∀ (l : Submodule K W) P,
  finrank K l = 1 → EffectiveForm L Ω (c l - P) → 0 < B (convex_measure_eq_lem_120 K t) P → B P P ≤ 0

def IsArtinGaloisLePred104 : Prop := IsSubmodulePropPred12 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c _ => ∀ (ρ : ℕ) (e : Basis (Fin ρ) K W) M H,
  WittSubspaceWeightNs2 L Ω G e M → (∀ i, 0 ≤ B H (M i - D)) → (∀ E, EffectiveForm L Ω E → 0 ≤ B H E) → ∀ A, B H (c A) ≤ B H (c ⊤)

def IsSubmoduleIffPred54 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W) (o : artinGaloisDef_192 (Fin ρ)) M, (∀ i j, ArtinGaloisNormNs2 o i j ↔ i < j) →
    (CoreArithmeticNs908 L Ω G e M ↔ Chain2 L Ω o G e M) ∧ (Chain2 L Ω o G e M → Submodule.span K (G : Set W) = ⊤)

def IsCoreArithmeticEqPred3038 : Prop := WittSubspaceNs1140 → IsWeightedHomogPrimeTotDegExistsPred → ContainsSpecialLinear
def IsArtinGaloisEqPred474 : Prop := PolynomialRingsNs232 → ContainsSpecialLinear → WittSubspaceLawsNs2
def IsArtinGaloisEqPred92 : Prop := Sub → IsSubmoduleIffPred2
def IsMatrixLinearEqPred1566 : Prop := WittSubspaceNs1140 → IsSubmoduleIffPred2 → CoreArithmeticNs3032 → IsCoreArithmeticExistsPred20 → MatrixLinearNs1654
def IsArtinGaloisEqPred1924 : Prop := IsSubmoduleExistsPred62 → MatrixLinearNs1654 → IsSubmoduleExistsPred12
def IsWittSubspaceEqPred878 : Prop := IsSubmoduleIffPred2 → CoreArithmeticNs102
def IsArtinGaloisEqPred1386 : Prop := IsSumIffPred18
def IsArtinGaloisEqPred1182 : Prop := CoreArithmeticNs32
def IsArtinGaloisEqPred58 : Prop := Base → MatrixLinearNs1578 → MatrixLinearNs30 → ArtinGaloisNs658
def IsCoreArithmeticEqPred184 : Prop := Base → IsSubadditiveTensorNorm → IsSubmoduleExistsPred62 → ArtinGaloisNs658 → ArtinGaloisNs1996
def PolynomialRingsStruct400 : Prop := Base → IsSubadditiveTensorNorm → ArtinGaloisNs1996 → ConvexMeasurePermNs
def IsArtinGaloisEqPred2228 : Prop := PolynomialRingsNs232 → CardSumStruct → IsWeightedHomogPrimeTotDegExistsPred → IsCardSumExistsPred16
def IsArtinGaloisEqPred406 : Prop := PolynomialRingsNs232 → WittSubspaceNs1140 → IsSubmoduleExistsPred62 → CoreArithmeticNs32 → IsSumIffPred18 → ConvexMeasurePermNs → IsArtinGaloisExistsPred64 → IsCardSumExistsPred16 → IsFinrankSubmoduleLePred6
def IsArtinGaloisEqPred1396 : Prop := Count2
def IsArtinGaloisEqPred1910 : Prop := Count2 → IsWeightedHomogPrimeTotDegExistsPred → IsArtinGaloisExistsPred422
def IsArtinGaloisEqPred2022 : Prop := WittSubspaceNs1140 → IsSubmoduleExistsPred62 → CoreArithmeticNs32 → IsSumIffPred18 → ConvexMeasurePermNs → IsSumExistsPred46 → IsArtinGaloisExistsPred422 → IsFinrankSubmoduleSumExistsPred2
def IsArtinGaloisEqPred1020 : Prop := IsSubmoduleExistsPred62 → ContainsSpecialLinear → IsFinrankSubmoduleLePred2
def IsArtinGaloisEqPred820 : Prop := IsSubmoduleExistsPred62 → IsArtinGaloisLePred104
def IsArtinGaloisEqPred1500 : Prop := IsSubmoduleIffPred54
def IsArtinGaloisEqPred286 : Prop := WittSubspaceNs1140 → IsSubmoduleExistsPred62 → IsSubmoduleIffPred54 → IsSubmoduleExistsPred50
def IsArtinGaloisEqPred1132 : Prop := MatrixLinearStruct324 → PolynomialRingsNs232 → WittSubspaceLawsNs2 → WittSubspaceNs1140 → IsSubmoduleExistsPred62 → IsSubmoduleIffPred54 → IsSubmoduleExistsPred12 → CoreArithmeticNs102 → IsSumIffPred18 → ConvexMeasurePermNs →
  IsFinrankSubmoduleLePred6 → IsFinrankSubmoduleSumExistsPred2 → IsFinrankSubmoduleLePred2 → IsArtinGaloisLePred104 → IsSumLePred102

end Arithmetic2.Parshin.MatrixLinearNs1896
