module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module MeasureTheory

def aux_sym_6085 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def curveArea_2 (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖aux_sym_6085 W x‖⁻¹

noncomputable def integralWeierstrassDef (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x : ℝ | 0 < aux_sym_6085 W x}, (√(aux_sym_6085 W x))⁻¹

def weierstrassComplexDef_10 (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def complexDef_387 (L : PeriodPair) : ℝ := |(L.ω₁ * (starRingEnd ℂ) L.ω₂).im|

noncomputable def auxDef_564 (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

noncomputable def faltingsHeightIntInternal (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea_2 (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def weierstrassFinrankRingHomDef (W : WeierstrassCurve F) : ℝ :=
  (logMinDisc_2 W - (∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea_2 (W.map σ) ^ 6)) / finrank ℚ F) / 12

noncomputable def naiveCurveHeightInternal (W : WeierstrassCurve F) : ℝ :=
  logMinDisc_2 W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖)) / finrank ℚ F

end NumberField

def weierstrassLogDef_7 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    faltingsHeightIntInternal W ≤ (1 / 2 + δ) * log (aux_sym_5228 W) + C

def weierstrassComplexNormDef_8 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    c * (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ)) ≤ integralWeierstrassDef (W.map (Int.castRingHom ℝ)) ∧
    ∀ L : PeriodPair, weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
      c * (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ)) ≤ ‖ω‖

def weierstrassProdDef_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C * (aux_sym_5228 W : ℝ) ^ δ

def weierstrassNumberFieldFinrankDef_52 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeightInternal W ≤ (6 + δ) * logTameCond_2 W + A * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef_48 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeightInternal W ≤ (6 + δ) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C

def weierstrassNumberFieldFinrankDef_33 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      weierstrassFinrankRingHomDef W ≤ (1 / 2 + δ) * logTameCond_2 W + A * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef_10 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      weierstrassFinrankRingHomDef W ≤ (1 / 2 + δ) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C

def auxDef_481 : Prop := aux_decl_844 → weierstrassLogDef_7 ∧ weierstrassComplexNormDef_8 ∧ weierstrassProdDef_2

def auxDef_1163 : Prop := auxDef_122 → weierstrassNumberFieldFinrankDef_52 ∧ weierstrassNumberFieldFinrankDef_33

def auxDef_2912 : Prop := auxDef_2601 → weierstrassNumberFieldFinrankDef_48 ∧ weierstrassNumberFieldFinrankDef_10

def weierstrassLogDef_9 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
      faltingsHeightIntInternal W ≤
        log 6 + (log K + (1 + ε) * log (36 * (aux_sym_5228 W : ℝ))) / (2 * (1 - 5 * ε))

def auxDef_4516 : Prop := weierstrassLogDef_7 → aux_decl_844

def integrableWeierstrassComplexDef : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖aux_sym_6085 W x‖⁻¹

def weierstrassComplexDef : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → auxDef_564 W ^ (-(1 / 6 : ℝ)) ≤ curveArea_2 W

def auxDef_12820 : Prop := integrableWeierstrassComplexDef → weierstrassComplexDef

def weierstrassComplexNormDef_4 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea_2 W ≤ C * auxDef_564 W ^ (-(1 / 6 : ℝ)) * (1 + log (auxDef_564 W / ‖W.Δ‖))

def integrableWeierstrassDef : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    IntegrableOn (fun x : ℝ => (√(aux_sym_6085 W x))⁻¹) {x : ℝ | 0 < aux_sym_6085 W x}

def weierstrassDef_37 : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    (1 / 3) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) ≤ integralWeierstrassDef W

def auxDef_6977 : Prop := integrableWeierstrassDef → weierstrassDef_37

def complexFinsetSumDef_4 : Prop :=
  ∀ (L : PeriodPair) (n : ℕ), 4 ≤ n →
    ((2 * n + 1) * (n - 3) : ℂ) * ((2 * n - 1) * L.G (2 * n)) =
      3 * ∑ m ∈ Finset.Icc 2 (n - 2),
        ((2 * m - 1) * L.G (2 * m)) * ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m)))

def weierstrassComplexNormDef_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), weierstrassComplexDef_10 W L → ∀ ω ∈ L.lattice, ω ≠ 0 →
    auxDef_564 W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖

def auxDef_3669 : Prop := complexFinsetSumDef_4 → weierstrassComplexNormDef_2

def weierstrassComplexDef_28 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), weierstrassComplexDef_10 W L →
    (1 / 2) * auxDef_564 W ^ (-(1 / 6 : ℝ)) ≤ complexDef_387 L

def auxDef_4800 : Prop := weierstrassComplexNormDef_2 → weierstrassComplexDef_28

def weierstrassComplexDef_18 : Prop :=
  ∀ L : PeriodPair, (∀ x : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = x) ∧
    ∀ z ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP z = L.weierstrassP w →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice

def weierstrassComplexDef_9 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), weierstrassComplexDef_10 W L → curveArea_2 W = complexDef_387 L

def auxDef_7671 : Prop := weierstrassComplexDef_18 → weierstrassComplexDef_9

def weierstrassComplexDef_31 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → ∃ L : PeriodPair, weierstrassComplexDef_10 W L

def weierstrassComplexNormDef_5 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (C : WeierstrassCurve.VariableChange ℂ),
    ‖(C • W).Δ‖ * curveArea_2 (C • W) ^ 6 = ‖W.Δ‖ * curveArea_2 W ^ 6

def weierstrassLogDef_8 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    logMinDisc_2 (W.baseChange ℚ) = log |(W.Δ : ℝ)| ∧
    logTameCond_2 (W.baseChange ℚ) = log (aux_sym_5228 W) ∧
    weierstrassFinrankRingHomDef (W.baseChange ℚ) = faltingsHeightIntInternal W

def weierstrassNumberFieldLogDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    12 * weierstrassFinrankRingHomDef W ≤ naiveCurveHeightInternal W + log 1729

def auxDef_9760 : Prop := weierstrassComplexDef → weierstrassNumberFieldLogDef_4

def weierstrassNumberFieldLogDef_6 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    naiveCurveHeightInternal W ≤ 12 * weierstrassFinrankRingHomDef W + 6 * log (1 + ht (aux_sym_4971 W)) + C

def auxDef_8781 : Prop := weierstrassComplexDef → weierstrassComplexNormDef_4 → weierstrassNumberFieldLogDef_6

def weierstrassNumberFieldFinrankDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    naiveCurveHeightInternal W ≤ ht (aux_sym_4971 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def weierstrassNumberFieldLogDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (ε B : ℝ), W.Δ ≠ 0 → 0 < ε →
    ε < 1 / 5 → -(1 + ε) * log 2 ≤ B →
    (W.c₄ ≠ 0 → W.c₆ ≠ 0 → ht (aux_sym_4971 W / 1728) ≤ (1 + ε) * finrankIdealLogDef_6 (aux_sym_4971 W / 1728) + B) →
      (1 - 5 * ε) / 6 * naiveCurveHeightInternal W ≤ (1 + ε) * (logTameCond_2 W + 9) + B

def auxDef_9295 : Prop :=
  auxDef_13143 → weierstrassNumberFieldFinrankDef_29 → weierstrassNumberFieldLogDef_5 → weierstrassNumberFieldFinrankDef_3 → weierstrassNumberFieldLogDef_2

def auxDef_8785 : Prop := weierstrassNumberFieldLogDef_2 → weierstrassNumberFieldLogDef_4 → auxDef_1163 ∧ auxDef_2912

def AuxNs6130 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ

def auxDef_7977 : Prop :=
  weierstrassComplexDef → weierstrassDef_37 → weierstrassComplexNormDef_2 → AuxNs6130 → weierstrassDef_55 →
    weierstrassLogDef_7 ∧ weierstrassComplexNormDef_8 ∧ weierstrassProdDef_2

def auxDef_4954 : Prop :=
  weierstrassComplexDef → (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K → weierstrassDef_56 ε K) → weierstrassLogDef_9

def auxDef_2653 : Prop := weierstrassComplexDef → weierstrassComplexNormDef_4 → weierstrassLogDef_7 → weierstrassDef_55

def weierstrassCoprimeDef_2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimalInternal W ∧ (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧
      aux_sym_5228 W ≤ 4 * aux_sym_9553 (a * b * c)

def auxDef_1445 : Prop := weierstrassCoprimeDef_2 → weierstrassDef_55 → aux_decl_844

end AuxNs3019
