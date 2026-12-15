module
public import Proofs.ConvexMeasure.CorollariesNormIntegral
public import Proofs.AbelianHeights.CorollariesMatrixDet74
public import Proofs.MatrixLinear.CorollariesNormExistsPred26

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

def coreArithmeticDef_444 (n : ℕ) : ℕ := (2 * (n + 1)) ^ 2 ^ (n + 1)

def abelianHeightsDef_536 (C : ℕ → ℕ) (n : ℕ) : ℕ := C (2 * n + 1) ^ 2

def abelianHeightsDef_680 (S C : ℕ → ℕ) (n : ℕ) : ℕ := 64 * S (4 * n + 3) * C (4 * n + 3)

def abelianHeightsDef_696 : ℕ → ℕ := abelianHeightsDef_680 (abelianHeightsDef_536 coreArithmeticDef_444) coreArithmeticDef_444

def abelianHeightsDef_50 : ℕ := 46176 ^ 3 + 7749120 ^ 2

def abelianHeightsDef_258 (C : ℕ) : ℕ := 2 * (Nat.log 2 C + 1) + 90

def abelianHeightsDef_590 : ℕ := 60 * (16 * abelianHeightsDef_258 abelianHeightsDef_50)

def abelianHeightsDef_738 (c : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1)

def abelianHeightsDef_356 : ℕ → ℕ := abelianHeightsDef_738 abelianHeightsDef_590 abelianHeightsDef_696

def IsCardLePred134 (C : ℕ → ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def IsAbelianHeightsLePred6 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a → IsCardAbsLePred a →
    ∀ Y : ℝ, 0 < Y → normIntegralDef f (ideal_exists_lem 1 Y) ≤ ENNReal.ofReal (C n * Y ^ (-1 - 1 / ((n : ℝ) + 1)))

def IsAbelianHeightsLePred104 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a → IsCardAbsLePred a →
    normSumIntegralDef f ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

def IsHasSumNormExistsPred (C : ℕ) : Prop :=
  ∃ (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def IsInjAbsLePred2 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → IsHasSumEventuallyPred w →
    (∀ τ : ℍ, w (matrixDetDef_74 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def IsCardAbsNePred (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → IsHasSumEventuallyPred w → IsHasSumEventuallyPred w' →
    (∀ τ : ℍ, w (matrixDetDef_74 M • τ) = w τ) → (∀ τ : ℍ, w' (matrixDetDef_74 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def IsAbelianHeightsNeZeroPred24 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    IsPrimeEqZeroPred6 W a → CoreArithmeticNs2810 f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, abelianHeightsDef_800 a (δ i • I) - abelianHeightsDef_800 a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def IsAbelianHeightsExistsPred198 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    IsPrimeEqZeroPred6 W a → CoreArithmeticNs2810 f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ IsAbelianHeightsMemPred4 (Gamma0 M) a c L

def IsAbelianHeightsExistsPred224 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsAbelianHeightsPropPred32 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) *
          normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def IsAbelianHeightsExistsPred100 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsAbelianHeightsPropPred32 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

def IsAbelianHeightsEqPred980 : Prop := IsCardLePred134 coreArithmeticDef_444

def IsAbelianHeightsEqPred966 : Prop :=
  ∀ C : ℕ → ℕ, IsHasSumNormSumEqZeroPred → IsCardLePred134 C → IsAbelianHeightsLePred6 (abelianHeightsDef_536 C)

def IsAbelianHeightsEqPred536 : Prop :=
  ∀ S C : ℕ → ℕ, IsAbelianHeightsLePred6 S → CombinatoricsGraphNs310 → IsAbsSumLePred → IsCardLePred134 C →
    IsAbelianHeightsLePred104 (abelianHeightsDef_680 S C)

def IsAbelianHeightsEqPred170 : Prop := IsHasSumNormExistsPred abelianHeightsDef_50

def IsAbelianHeightsLePred28 : Prop :=
  ∀ C₁ : ℕ, 1 ≤ C₁ → ∀ (M m : ℕ) (Y A₀ A₁ : ℝ), 1 ≤ M →
    1 / (8 * (M : ℝ) ^ 2) ≤ Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) →
    (∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) →
    (m : ℝ) ≤ abelianHeightsDef_258 C₁ * (M : ℝ) ^ 2 * log (2 * M)

def IsAbelianHeightsLePred22 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ConvexMeasureNs286 → CombinatoricsGraphNs950 → IsHasSumNormExistsPred C → CoreArithmeticNs2992 →
    MatrixLinearNs178 → IsAbelianHeightsLePred28 → IsInjAbsLePred2 (abelianHeightsDef_258 C)

def IsAbelianHeightsEqPred196 : Prop := ∀ C : ℕ, IsInjAbsLePred2 C → IsCardAbsNePred C

def IsAbelianHeightsEqPred806 : Prop :=
  ∀ C : ℕ, IsCardAbsNePred C → IsAbsExistsPred314 → MatrixLinearNs1624 → AbelianHeightsNs472 → IsHasSumEventuallyPred2 →
    ComplexAnalyticNs44 → IsAbelianHeightsNeZeroPred24 (16 * C)

def IsAbelianHeightsEqPred560 : Prop :=
  ∀ C : ℕ, IsAbelianHeightsNeZeroPred24 C → IsAbelianHeightsExistsPred192 → ComplexAnalyticNs44 → IsAbelianHeightsExistsPred198 (60 * C)

def IsAbelianHeightsEqPred1000 : Prop :=
  ∀ (c : ℕ) (P : ℕ → ℕ), AbelianHeightsNs170 → LinearRecurrenceNs114 → IsAbelianHeightsExistsPred198 c → IsAbelianHeightsExistsPred232 →
    IsAbelianHeightsLePred104 P → IsAbelianHeightsLePred80 → IsAbelianHeightsExistsPred224 (abelianHeightsDef_738 c P)

end Corollaries
