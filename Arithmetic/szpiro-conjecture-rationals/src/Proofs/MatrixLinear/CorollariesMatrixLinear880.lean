module
public import Proofs.AbelianHeights.CorollariesAbelianHeights750
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1194
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEqPart3
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def matrixLinearDef_880 : ℕ := 128

def matrixLinearDef_502 (d s k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (d * s) ^ k

def matrixLinearDef_1322 (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  C r (2 * n + 1) * t ^ 2 * P (2 * n + 1) * R k

def matrixLinearDef_130 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  96 * m * l * (n + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3)

def matrixLinearDef_690 (S : ℕ → ℕ → ℕ → ℕ) (d k n : ℕ) : ℕ :=
  2 ^ (k * (k - 1) / 2) * S k 0 n * (2 * d) ^ (k - 1)

def matrixLinearDef_158 (d k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1)

def matrixLinearDef_1436 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  1 + matrixLinearDef_1322 C P R t r k n + matrixLinearDef_130 m l C P n

def matrixLinearDef_1250 (D : ℕ → ℕ) (n : ℕ) : ℕ := D n * (2 ^ 12 * 3 ^ 3) ^ 3

def matrixLinearDef_1574 (S : ℕ → ℕ → ℕ → ℕ) (r k n : ℕ) : ℕ := S r k n * (2 ^ 12 * 3 ^ 3) ^ 2

def matrixLinearDef_356 (K : ℕ → ℕ) : ℕ → ℕ := matrixLinearDef_502 (abelianHeightsDef_488 (K 49)) matrixLinearDef_880

def matrixLinearDef_208 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  matrixLinearDef_1322 abelianHeightsDef_764 (abelianHeightsDef_248 K) (matrixLinearDef_356 K) (abelianHeightsDef_252 (K 49))

def matrixLinearDef_468 (K : ℕ → ℕ) : ℕ → ℕ :=
  matrixLinearDef_130 abelianHeightsDef_590 abelianHeightsDef_312 abelianHeightsDef_764 (abelianHeightsDef_248 K)

def matrixLinearDef_950 (K : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  matrixLinearDef_690 (matrixLinearDef_208 K) (abelianHeightsDef_488 (K 49))

def matrixLinearDef_1622 (K : ℕ → ℕ) : ℕ → ℕ := matrixLinearDef_158 (abelianHeightsDef_488 (K 49))

def matrixLinearDef_504 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  matrixLinearDef_1436 abelianHeightsDef_590 abelianHeightsDef_312 abelianHeightsDef_764 (abelianHeightsDef_248 K) (matrixLinearDef_356 K)
    (abelianHeightsDef_252 (K 49))

def matrixLinearDef_994 (K : ℕ → ℕ) : ℕ → ℕ := matrixLinearDef_1250 (coreArithmeticDef_2054 K)

def matrixLinearDef_882 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := matrixLinearDef_1574 (matrixLinearDef_208 K)

open scoped Classical in
def IsMatrixLinearExistsPred642 (C : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ WittSubspaceStruct44 A B), wittSubspaceDef_222 A B ≠ 0 ∧ IsPrimeDvdPred4 A B ∧
      log (normDef (W.map (Int.castRingHom ℂ))) ≤ C * logAbsDef A B ∧
      ∀ P, matrixLinearDef_1100 (W.baseChange ℚ) P = logHeightDef_4 (e P)

open scoped Classical in
def IsLinIndepNeZeroPred2 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      log (normDef (W.map (Int.castRingHom ℂ))) ^ k ≤ C k * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

open scoped Classical in
def IsLinIndepNormLePred (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsPadicValPrimeIffPred2 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p r) → m ≠ 0 →
        (m : ℝ) ≤ C n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def IsLinIndepNormLePred4 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, matrixLinearDef_1100 (W.baseChange ℚ) (Q i) ≤ C k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def IsLinIndepSubmoduleExistsPred4 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, matrixLinearDef_1100 (W.baseChange ℚ) (Q i) ≤ C k * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

open scoped Classical in
def IsLinIndepNormEqPred (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ B : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    B = C r k n * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + 1 / ((n : ℝ) + 1)) *
      (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ m : ℕ, m ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p s) → (m : ℝ) ≤ B)

def IsMatrixLinearExistsPred576 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsAbelianHeightsPropPred32 W L f ∧
      abelianHeightsDef_422 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * abelianHeightsDef_422 W ∧ 1 ≤ c ∧
      IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C n * (abelianHeightsDef_422 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

open scoped Classical in
def IsLinIndepNormNeZeroPred (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 → IsGloballyMinimal W →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsMatrixLinearEqPred1608 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    IsLinIndepNormLePred (matrixLinearDef_208 K) ∧ IsPadicValPrimeIffPred2 (matrixLinearDef_468 K) ∧
      IsLinIndepNormLePred4 (matrixLinearDef_950 K) ∧ IsLinIndepNeZeroPred2 (matrixLinearDef_356 K)

def IsMatrixLinearEqPred496 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    IsLinIndepNormEqPred (matrixLinearDef_504 K) ∧ IsLinIndepSubmoduleExistsPred4 (matrixLinearDef_1622 K)

def IsMatrixLinearEqPred1444 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsWittSubspaceExistsPred216 →
    IsMatrixLinearExistsPred576 (matrixLinearDef_994 K) ∧ IsLinIndepNormNeZeroPred (matrixLinearDef_882 K)

def IsMatrixLinearEqPred630 : Prop := IsAbelianHeightsNeZeroPred84 → IsTendstoNeZeroPred → IsMatrixLinearExistsPred642 matrixLinearDef_880

def IsMatrixLinearEqPred286 : Prop :=
  ∀ d s : ℕ, IsMatrixLinearExistsPred642 s → IsWittSubspaceNeZeroPred16 → IsAbelianHeightsNeZeroPred56 (1 / (d : ℝ)) → IsMatrixDetSumExistsPred2 →
    IsLinIndepNeZeroPred2 (matrixLinearDef_502 d s)

def IsMatrixLinearEqPred976 : Prop :=
  ∀ (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), AbelianHeightsNs170 → LinearRecurrenceNs114 →
    IsAbelianHeightsNeZeroPred66 → IsNormLePred30 C → IsNormNeZeroPred20 P → IsMatrixLinearExistsPred642 s →
    IsCardNeZeroPred2 t → IsLinIndepNeZeroPred2 R → IsLinIndepNormLePred (matrixLinearDef_1322 C P R t)

def IsMatrixLinearEqPred926 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ), AbelianHeightsNs170 → LinearRecurrenceNs114 → IsPrimeLePred22 →
    IsAbelianHeightsNeZeroPred66 → IsAbelianHeightsExistsPred198 m → IsPrimeExistsPred28 → IsPrimeExistsPred226 l →
    IsNormLePred30 C → IsNormNeZeroPred20 P → IsPadicValPrimeIffPred2 (matrixLinearDef_130 m l C P)

def IsMatrixLinearEqPred1300 : Prop :=
  ∀ (S : ℕ → ℕ → ℕ → ℕ) (d s : ℕ), IsLinIndepNormLePred S → IsAbsNeZeroPred42 → IsMatrixLinearExistsPred642 s →
    IsWittSubspaceNeZeroPred16 → IsAbelianHeightsNeZeroPred56 (1 / (d : ℝ)) → IsMatrixDetSumExistsPred2 →
    IsLinIndepNormLePred4 (matrixLinearDef_690 S d)

def IsMatrixLinearEqPred1342 : Prop :=
  ∀ d s : ℕ, IsMatrixLinearExistsPred642 s → IsWittSubspaceNeZeroPred16 → IsAbelianHeightsNeZeroPred56 (1 / (d : ℝ)) → IsMatrixDetSumExistsPred2 →
    IsLinIndepSubmoduleExistsPred4 (matrixLinearDef_158 d)

def IsMatrixLinearEqPred1854 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), AbelianHeightsNs170 → LinearRecurrenceNs114 →
    IsPrimeLePred22 → IsAbelianHeightsNeZeroPred66 → IsAbelianHeightsExistsPred198 m → IsPrimeExistsPred28 → IsPrimeExistsPred226 l →
    IsNormLePred30 C → IsNormNeZeroPred20 P → IsMatrixLinearExistsPred642 s → IsCardNeZeroPred2 t →
    IsLinIndepNeZeroPred2 R → IsLinIndepNormEqPred (matrixLinearDef_1436 m l C P R t)

def IsMatrixLinearEqPred1278 : Prop :=
  ∀ (D : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ), IsAbelianHeightsExistsPred252 → AbelianHeightsNs170 → IsWittSubspaceNeZeroPred50 →
    IsAbelianHeightsNeZeroPred66 → IsWittSubspaceNeZeroPred36 → IsAbelianHeightsExistsPred100 D → IsLinIndepNormLePred S →
    IsWittSubspaceExistsPred216 → IsMatrixLinearExistsPred576 (matrixLinearDef_1250 D) ∧
      IsLinIndepNormNeZeroPred (matrixLinearDef_1574 S)

def IsComputableEqPred104 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (fun p : ℕ × ℕ × ℕ => matrixLinearDef_208 K p.1 p.2.1 p.2.2) ∧
    Computable (matrixLinearDef_468 K) ∧ Computable₂ (matrixLinearDef_950 K) ∧
    Computable (matrixLinearDef_356 K) ∧ Computable (matrixLinearDef_1622 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => matrixLinearDef_504 K p.1 p.2.1 p.2.2) ∧
    Computable (matrixLinearDef_994 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => matrixLinearDef_882 K p.1 p.2.1 p.2.2)

end Corollaries
