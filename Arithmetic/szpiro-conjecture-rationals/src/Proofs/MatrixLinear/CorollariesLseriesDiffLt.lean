module
public import Proofs.ConvexMeasure.CorollariesNormIntegral
public import Proofs.WittSubspace.CorollariesAbelianHeights798

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def IsLseriesDiffLtPred (a : ℕ → ℤ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = LSeries (fun n => (a n : ℂ)) s

def IsMatrixLinearExistsPred600 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : Prop :=
  ∃ w : ℤˣ, ∀ τ τ' : ℍ, (M : ℂ) * τ * τ' = -1 → f τ' = ((w : ℤ) : ℂ) * M * (τ : ℂ) ^ 2 * f τ

def MatrixLinearNs106 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) : Prop :=
  (θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) ∨ (θ = 1 / 4 ∧ IsMatrixLinearExistsPred600 f)

open scoped Classical in
noncomputable def matrixLinearDef_1100 (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m

open scoped Classical in
noncomputable def core_arithmetic_eq_lem_88 (W : WeierstrassCurve ℚ) {k : ℕ} (P : Fin k → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j => (matrixLinearDef_1100 W (P i + P j) - matrixLinearDef_1100 W (P i) - matrixLinearDef_1100 W (P j)) / 2).det

open scoped Classical in
noncomputable def cardDef_30 (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

open scoped Classical in
def IsLinIndepNormExistsPred8 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (M : ℝ) ^ (1 / 2 + θ + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
          core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsPadicValPrimeIffPred : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) → n ≠ 0 →
        (n : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def IsLinIndepNormExistsPred2 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, matrixLinearDef_1100 (W.baseChange ℚ) (Q i) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def IsLinIndepExistsPred4 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      c * log (normDef (W.map (Int.castRingHom ℂ))) ^ k ≤ core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsMatrixLinearEqPred1540 : Prop := IsAbelianHeightsExistsPred226 → IsLinIndepNormExistsPred8 ∧ IsPadicValPrimeIffPred ∧ IsLinIndepNormExistsPred2 ∧ IsLinIndepExistsPred4

def IsMatrixLinearExistsPred452 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a →
    (∃ G, IsLseriesDiffLtPred a G) ∧ ∀ G, IsLseriesDiffLtPred a G → ∀ s : ℂ,
      MellinConvergent (fun t : ℝ => f (ofComplex (Complex.I * t))) s ∧
      G s = (2 * π : ℂ) ^ s / Complex.Gamma s * mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s

def IsInjNeZeroPred6 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a →
    IsCardAbsLePred a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def IsAbelianHeightsEqPred650 : Prop := IsHasSumNormSumEqZeroPred → CombinatoricsGraphNs310 → IsMeasurableDvdPred → IsAbelianHeightsExistsPred214 → IsInjNeZeroPred6

def IsNormAbsExistsPred12 : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def IsNormAbsExistsPred6 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → CoreArithmeticNs2810 f a →
    IsCardAbsLePred a → IsLseriesDiffLtPred a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def IsMatrixLinearEqPred1762 : Prop := IsMatrixLinearExistsPred452 → IsInjNeZeroPred6 → IsNormAbsExistsPred12 → IsNormAbsExistsPred6

def IsDiffNormAbsExistsPred : Prop :=
  ∀ A δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G →
    (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * exp (δ * m)

def IsNormExistsPred30 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ)
    (θ : ℝ), 1 ≤ M → CoreArithmeticNs2810 f a → a 1 = 1 → IsCardAbsLePred a → IsLseriesDiffLtPred a G →
    MatrixLinearNs106 f G θ → ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ)

def IsNormExistsPred62 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ),
    1 ≤ M → CoreArithmeticNs2810 f a → IsCardAbsLePred a → IsLseriesDiffLtPred a G → IsMatrixLinearExistsPred600 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * (M : ℝ) ^ (1 / 4 + δ)

def IsMatrixLinearEqPred818 : Prop := IsMatrixLinearExistsPred452 → CombinatoricsGraphNs954 → IsNormExistsPred62

def IsMatrixLinearEqPred1164 : Prop := IsNormAbsExistsPred6 → IsDiffNormAbsExistsPred → IsNormExistsPred62 → IsNormExistsPred30

def IsPrimeExistsPred28 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M l : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M →
    IsPrimeEqZeroPred6 W a → CoreArithmeticNs2810 f a → IsLseriesDiffLtPred a G → l.Prime → ¬ l ∣ M → ¬ (l : ℤ) ∣ W.Δ →
      ∃ γ ∈ Gamma0 M, ((l + 1 - cardZmodDef W l : ℤ) : ℂ) * G 1 = abelianHeightsDef_800 a (γ • I) - abelianHeightsDef_800 a I

def IsMatrixLinearEqPred1904 : Prop := IsMatrixLinearExistsPred452 → ComplexAnalyticNs44 → IsPrimeExistsPred28

def IsPrimeExistsPred100 : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def IsMatrixLinearEqPred778 : Prop :=
  AbelianHeightsNs170 → LinearRecurrenceNs114 → IsPrimeLePred22 → IsAbelianHeightsNeZeroPred66 → IsAbelianHeightsExistsPred110 → IsPrimeExistsPred28 →
    IsPrimeExistsPred100 → IsNormExistsPred30 → IsNormExistsPred98 → IsPadicValPrimeIffPred

def IsMatrixDetSumExistsPred2 : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm → 0 < μ →
    (∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, B i j * v i * v j) →
      ∃ U : GL (Fin k) ℤ, ∏ l, ∑ i, ∑ j, B i j * U l i * U l j ≤ (4 / 3) ^ (k * (k - 1) / 2) * B.det

open scoped Classical in
def IsMatrixLinearExistsPred160 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ WittSubspaceStruct44 A B), wittSubspaceDef_222 A B ≠ 0 ∧ IsPrimeDvdPred4 A B ∧
      c * log (normDef (W.map (Int.castRingHom ℂ))) ≤ logAbsDef A B ∧
      ∀ P, matrixLinearDef_1100 (W.baseChange ℚ) P = logHeightDef_4 (e P)

def IsMatrixLinearEqPred276 : Prop := IsAbelianHeightsNeZeroPred84 → IsTendstoNeZeroPred → IsMatrixLinearExistsPred160

def IsMatrixLinearEqPred746 : Prop :=
  IsMatrixLinearExistsPred160 → IsWittSubspaceNeZeroPred16 → IsWittSubspaceExistsPred290 → IsMatrixDetSumExistsPred2 → IsLinIndepExistsPred4

def IsMatrixLinearEqPred156 : Prop :=
  AbelianHeightsNs170 → LinearRecurrenceNs114 → IsAbelianHeightsNeZeroPred66 → IsNormExistsPred30 → IsNormExistsPred98 →
    IsMatrixLinearExistsPred160 → IsCardExistsPred76 → IsLinIndepExistsPred4 → IsLinIndepNormExistsPred8

def IsMatrixLinearEqPred1660 : Prop :=
  IsLinIndepNormExistsPred8 → IsAbsNeZeroPred42 → IsMatrixLinearExistsPred160 → IsWittSubspaceNeZeroPred16 → IsWittSubspaceExistsPred290 → IsMatrixDetSumExistsPred2 →
    IsLinIndepNormExistsPred2

end Corollaries
