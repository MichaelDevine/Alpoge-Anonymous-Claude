module
public import Proofs.Measure.MeasurableMeasureIntegral66
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

def auxDef_2057 (n : ℕ) : ℕ := (2 * (n + 1)) ^ 2 ^ (n + 1)

def auxDef_8515 (C : ℕ → ℕ) (n : ℕ) : ℕ := C (2 * n + 1) ^ 2

def auxDef_11182 (S C : ℕ → ℕ) (n : ℕ) : ℕ := 64 * S (4 * n + 3) * C (4 * n + 3)

def auxDef_11450 : ℕ → ℕ := auxDef_11182 (auxDef_8515 auxDef_2057) auxDef_2057

def auxDef_763 : ℕ := 46176 ^ 3 + 7749120 ^ 2

def logDef_40 (C : ℕ) : ℕ := 2 * (Nat.log 2 C + 1) + 90

def auxDef_9683 : ℕ := 60 * (16 * logDef_40 auxDef_763)

def auxDef_12320 (c : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1)

def auxDef_5445 : ℕ → ℕ := auxDef_12320 auxDef_9683 auxDef_11450

def cardDef_150 (C : ℕ → ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def ennrealDef (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a → cardDef_11 a →
    ∀ Y : ℝ, 0 < Y → aux_sym_6545 f (aux_sym_314 1 Y) ≤ ENNReal.ofReal (C n * Y ^ (-1 - 1 / ((n : ℝ) + 1)))

def auxDef_13404 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a → cardDef_11 a →
    integralComplexNormDef_2 f ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

def complexNormExpDef_13 (C : ℕ) : Prop :=
  ∃ (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def complexLogDef_6 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → complexEventuallyNhdsDef_15 w →
    (∀ τ : ℍ, w (aux_sym_9510 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def complexLogCardDef_2 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → complexEventuallyNhdsDef_15 w → complexEventuallyNhdsDef_15 w' →
    (∀ τ : ℍ, w (aux_sym_9510 M • τ) = w τ) → (∀ τ : ℍ, w' (aux_sym_9510 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def weierstrassComplexLogDef_2 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    weierstrassPrimeDef_23 W a → AuxNs4803 f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, aux_sym_10246 a (δ i • I) - aux_sym_10246 a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def weierstrassComplexLogDef_7 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    weierstrassPrimeDef_23 W a → AuxNs4803 f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ subgroupDef_36 (Gamma0 M) a c L

def weierstrassComplexDef_24 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    weierstrassComplexDef_33 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) *
          auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def weierstrassDef_22 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    weierstrassComplexDef_33 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

def auxDef_11890 : Prop := cardDef_150 auxDef_2057

def auxDef_11743 : Prop :=
  ∀ C : ℕ → ℕ, complexNormExpDef_2 → cardDef_150 C → ennrealDef (auxDef_8515 C)

def auxDef_6218 : Prop :=
  ∀ S C : ℕ → ℕ, ennrealDef S → AuxNs2166 → complexEnnrealNnrealDef → cardDef_150 C →
    auxDef_13404 (auxDef_11182 S C)

def auxDef_2218 : Prop := complexNormExpDef_13 auxDef_763

def logDef_39 : Prop :=
  ∀ C₁ : ℕ, 1 ≤ C₁ → ∀ (M m : ℕ) (Y A₀ A₁ : ℝ), 1 ≤ M →
    1 / (8 * (M : ℝ) ^ 2) ≤ Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) →
    (∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) →
    (m : ℝ) ≤ logDef_40 C₁ * (M : ℝ) ^ 2 * log (2 * M)

def auxDef_2821 : Prop :=
  ∀ C : ℕ, 1 ≤ C → AuxNs1130 → AuxNs6108 → complexNormExpDef_13 C → AuxNs5115 →
    AuxNs579 → logDef_39 → complexLogDef_6 (logDef_40 C)

def auxDef_2475 : Prop := ∀ C : ℕ, complexLogDef_6 C → complexLogCardDef_2 C

def auxDef_9812 : Prop :=
  ∀ C : ℕ, complexLogCardDef_2 C → complexDef_518 → aux_sym_6337 → aux_sym_8694 → weierstrassComplexEventuallyDef_2 →
    AuxNs1700 → weierstrassComplexLogDef_2 (16 * C)

def auxDef_6515 : Prop :=
  ∀ C : ℕ, weierstrassComplexLogDef_2 C → weierstrassDef_49 → AuxNs1700 → weierstrassComplexLogDef_7 (60 * C)

def auxDef_12129 : Prop :=
  ∀ (c : ℕ) (P : ℕ → ℕ), AuxNs1978 → AuxNs4869 → weierstrassComplexLogDef_7 c → auxDef_10300 →
    auxDef_13404 P → weierstrassComplexDef_28 → weierstrassComplexDef_24 (auxDef_12320 c P)

end AuxNs3019
