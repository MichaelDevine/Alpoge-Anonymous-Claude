module
public import Proofs.MatrixLinear.CorollariesLseriesDiffLt

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def IsNormExistsPred26 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ → ∀ Ω : ℝ,
      (Ω = IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤
          C * (M : ℝ) ^ (θ + δ) * normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def IsMatrixLinearEqPred1824 : Prop :=
  AbelianHeightsNs170 → LinearRecurrenceNs114 → IsNormExistsPred30 → IsAbsNeZeroPred42 → IsNormNeZeroPred2 → IsNormExistsPred26

def IsMatrixLinearExistsPred312 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), IsAbelianHeightsPropPred32 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (1 + δ) * normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def IsMatrixLinearEqPred1196 : Prop :=
  AbelianHeightsNs170 → LinearRecurrenceNs114 → IsAbelianHeightsExistsPred110 → IsAbelianHeightsExistsPred232 → IsAbelianHeightsExistsPred214 →
    IsAbelianHeightsLePred80 → IsMatrixLinearExistsPred312

open scoped Classical in
def IsLinIndepSubmoduleExistsPred10 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, matrixLinearDef_1100 (W.baseChange ℚ) (Q i) ≤ C * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsMatrixLinearEqPred126 : Prop :=
  IsMatrixLinearExistsPred160 → IsWittSubspaceNeZeroPred16 → IsWittSubspaceExistsPred290 → IsMatrixDetSumExistsPred2 → IsLinIndepSubmoduleExistsPred10

open scoped Classical in
def IsTendstoAbsNeZeroPred : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → 1 ≤ cardDef_30 W ∧
    (∀ P : W.toAffine.Point, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (nhds (matrixLinearDef_1100 W P))) ∧
    ∀ x y h, (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den)

def IsAbsIffPred24 : Prop :=
  ∀ (W : WeierstrassCurve ℝ) (L : PeriodPair) (Ω : ℝ), IsAbelianHeightsEqPred336 (W.map Complex.ofRealHom) L →
    (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) →
      IsAbsIntegralLtPred W = if 0 < W.Δ then 2 * |Ω| else |Ω|

def IsMatrixLinearEqPred120 : Prop := IsAbelianHeightsExistsPred152 → IsSumLePred36 → IsAbsIffPred24

open scoped Classical in
def IsLinIndepNormExistsPred4 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ B : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
    B = C * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ n : ℕ, n ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p s) → (n : ℝ) ≤ B)

def IsMatrixLinearEqPred1256 : Prop :=
  AbelianHeightsNs170 → LinearRecurrenceNs114 → IsPrimeLePred22 → IsAbelianHeightsNeZeroPred66 → IsAbelianHeightsExistsPred110 → IsPrimeExistsPred28 →
    IsPrimeExistsPred100 → IsNormExistsPred30 → IsNormExistsPred98 → IsMatrixLinearExistsPred160 → IsCardExistsPred76 → IsLinIndepExistsPred4 →
      IsLinIndepNormExistsPred4

def IsMatrixLinearEqPred1926 : Prop := IsAbelianHeightsExistsPred226 → IsLinIndepNormExistsPred4 ∧ IsLinIndepSubmoduleExistsPred10

end Corollaries
