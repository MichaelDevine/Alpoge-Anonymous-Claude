module
public import Proofs.AbelianHeights.CorollariesCoeffExistsPred18
public import Proofs.MatrixLinear.CorollariesNormExistsPred26
public import Proofs.AbelianHeights.CorollariesNumberFieldSchemesCurvesStruct92
public import Proofs.AbelianHeights.CorollariesMvpolyPolyWeighted

@[expose] public section

namespace Corollaries

open AbcStatement Arithmetic2.AbelianHeightsNs460 Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

def IsInjAbsLePred : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → IsHasSumEventuallyPred w → (∀ τ : ℍ, w (matrixDetDef_74 M • τ) = w τ) →
    ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)), ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
      (m : ℝ) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M)

def IsAbelianHeightsExistsPred98 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ),
    W.Δ ≠ 0 → IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M → IsPrimeEqZeroPred6 W a →
    CoreArithmeticNs2810 f a → ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ 200000 * log (2 * M) ∧ IsAbelianHeightsMemPred4 (Gamma0 M) a c L

def IsAbelianHeightsLePred14 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a → IsCardAbsLePred a →
    normSumIntegralDef f ≤ 10 * M * (1 + log M) ^ 4

def IsAbelianHeightsExistsPred32 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsAbelianHeightsPropPred32 W L f → ∃ c D : ℕ, 1 ≤ c ∧ IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def IsAbelianHeightsNeZeroPred92 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimal W →
      normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) ≤ sizeRoot ε K (abelianHeightsDef_422 W)

def IsAbelianHeightsExistsPred146 : Prop :=
  IsCoeffProdExistsPred → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsAbelianHeightsPropPred32 W L f ∧
        M ∣ 1728 * abelianHeightsDef_422 W ∧ 1 ≤ c ∧ IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * abelianHeightsDef_422 W * (9 + log (abelianHeightsDef_422 W)) ^ 6 *
          sizeRoot ε K (abelianHeightsDef_422 W) ^ 2

def IsNormLePred8 : Prop :=
  ∀ (r M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → CoreArithmeticNs2810 f a →
    IsCardAbsLePred a → IsLseriesDiffLtPred a G → IsMatrixLinearExistsPred600 f → ‖iteratedDeriv r G 1‖ ≤
      r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)

def IsNormAbsLePred10 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → CoreArithmeticNs2810 f a →
    IsCardAbsLePred a → IsLseriesDiffLtPred a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (100 * (1 + |s.im| + log M))

def abelianHeightsDef_448 (r n : ℕ) : ℕ :=
  r.factorial * (1000 * (n + 1)) ^ r * 3 ^ ((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)))

def IsDiffNormAbsNeZeroPred : Prop :=
  ∀ (r n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (100 * (1 + |s.im| + m))) →
      ‖iteratedDeriv r G 1‖ ≤ abelianHeightsDef_448 r n * exp (m / (n + 1))

def IsAbelianHeightsExistsPred116 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  (IsMatrixLinearExistsPred600 f ∧ B = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)) ∨
    ((∀ s : ℂ, 1 < s.re → G s ≠ 0) ∧ ∃ n : ℕ, B = abelianHeightsDef_448 r n * (M : ℝ) ^ (1 / (n + 1) : ℝ))

def IsCardNeZeroPred20 : Prop :=
  ∀ (ε K c : ℝ) (t : ℕ), 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → 0 < c →
    (∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P →
      c * logAbsDef A B ≤ logHeightDef_4 P) →
    (∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ s : Finset (WittSubspaceStruct44 A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), IsAbelianHeightsPropPred32 W L f → IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G →
      IsAbelianHeightsExistsPred116 f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (t : ℝ) ^ 2 * (4 / 3) ^ (k * k) * (2 / c) ^ k * B * sizeRoot ε K (abelianHeightsDef_422 W) *
            IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            matrixLinearDef_1100 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsAbsIffPred44 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (B : ℝ),
      IsAbelianHeightsPropPred32 W L f → IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → IsAbelianHeightsExistsPred116 f G 0 B →
      ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ s : ℚ, G 1 = s * Ω → G 1 ≠ 0 →
        |(s.num : ℝ)| ≤ 10 ^ 9 * (1 + log M) ^ 3 * B * sizeRoot ε K (abelianHeightsDef_422 W)

def PrimeStruct150 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ¬ IsMatrixZmodExistsPred4 W p → IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 40

def IsDiscrFinrankPrimeNeZeroPred4 : Prop :=
  (∀ (d : ℕ) (A : ℝ), ArtinGaloisNs1958 d (1 / 500) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ IsMatrixZmodExistsPred4 W p →
      ht (jInv W) ≤ 100 * primeSpectrumIdealNormIdealDef_14 W + 50 * |A| * (1 + log |(discr F : ℝ)|) + 3000) ∧
  ∀ K : ℕ, 1 ≤ K → NaturalInequalityAt (1 / 500) K → ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 →
    IsCoprime W.Δ W.c₄ → 3 ^ 350 * K ^ 7 ≤ abelianHeightsDef_422 W → p.Prime → 13 ≤ p →
      IsMatrixZmodExistsPred4 (W.baseChange ℚ) p

def IsMvpolyPolyLogHeightExistsPred32 (d : ℕ) (ε : ℝ) (e H : ℕ) (C : ℝ) : Prop :=
  ∃ (G : MvPolynomial (Fin 5 × Fin 2) ℤ) (e' : ℕ), e' ≤ e ∧ IsWeightedHomogMvpolyPolyNeZeroPred G e' ∧
    ∑ m ∈ G.support, (G.coeff m).natAbs ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin 5 → Fin 2 → F, IsAbelianHeightsNeZeroPred70 x →
      MvPolynomial.aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_50 x) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 x + ε * logHeightSumDef x + log |(discr F : ℝ)| + C

def IsMvpolyPolyWeightedHomogExistsPred22 : Prop :=
  ∀ (ε C : ℝ) (e H : ℕ), 0 < ε → ε ≤ 1 / 10 ^ 4 → (∀ d ≤ 24, IsMvpolyPolyLogHeightExistsPred32 d ε e H C) →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ G.IsWeightedHomogeneous ![2, 3, 4] w ∧
      w ≤ 2400 * e ∧ ∑ m ∈ G.support, (G.coeff m).natAbs ≤ (H + 2) ^ 600 * (e + 2) ^ (10 ^ 5 * (e + 1)) ∧
      ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
        MvPolynomial.eval ![x, y, a] G ≠ 0 →
          (1 - 6000 * ε) * ((1 / 2) * log (max |(x : ℝ)| 1) +
            (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2))) ≤
            log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + |C| + 200

end Corollaries
