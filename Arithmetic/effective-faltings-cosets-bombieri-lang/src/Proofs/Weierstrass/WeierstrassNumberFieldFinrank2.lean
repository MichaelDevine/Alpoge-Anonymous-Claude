module
public import Proofs.NumberField.NumberFieldFinrankIdeal6
public import Proofs.NumberField.NumberFieldFinrankLog5

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

def prodDef_40 (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

def IsGloballyMinimalInternal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

def aux_sym_5228 (W : WeierstrassCurve ℤ) : ℕ := prodDef_40 W.c₄ W.Δ

def aux_sym_1463 (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def auxDef_1079 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + δ)

def auxDef_5013 : Prop := aux_decl_844 → auxDef_1079

def auxDef_9751 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → aux_sym_1463 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C * (prodDef_40 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + δ)

def auxDef_12230 : Prop := aux_decl_844 → auxDef_9751

def weierstrassDef_9 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    (|W.Δ| : ℝ) ≤ C * (aux_sym_5228 W : ℝ) ^ (6 + δ)

def auxDef_5974 : Prop := aux_decl_844 → weierstrassDef_9

def weierstrassDef_55 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤ C * (aux_sym_5228 W : ℝ) ^ (6 + δ)

def auxDef_9450 : Prop := aux_decl_844 → weierstrassDef_55

def weierstrassDef_29 : Prop :=
  ∀ X : ℕ, {q : ℤ × ℤ | ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimalInternal W ∧
    aux_sym_5228 W ≤ X ∧ q = (W.c₄, W.c₆)}.Finite

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAtInternal (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

noncomputable def aux_sym_7900 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def AuxNs5239 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAtInternal v W.a₁ 0 ∧ DivAtInternal v W.a₂ 0 ∧ DivAtInternal v W.a₃ 0 ∧ DivAtInternal v W.a₄ 0 ∧ DivAtInternal v W.a₆ 0

def IsModelAtInternal (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ AuxNs5239 v W'

noncomputable def aux_sym_708 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def aux_sym_164 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if aux_sym_708 v W = 0 then 0
  else if ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) ∧ ¬ DivAtInternal v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc_2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_708 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond_2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_164 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def aux_sym_4971 (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

def weierstrassNumberFieldFinrankDef_61 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_2 W ≤ (6 + δ) * logTameCond_2 W + A * (1 + log |(discr F : ℝ)|)

def auxDef_1568 : Prop := auxDef_122 → weierstrassNumberFieldFinrankDef_61

def weierstrassNumberFieldFinrankDef_68 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_2 W ≤ (6 + δ) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C

def auxDef_1730 : Prop := auxDef_2601 → weierstrassNumberFieldFinrankDef_68

def weierstrassNumberFieldFinrankDef_42 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (aux_sym_4971 W) ≤ (6 + δ) * logTameCond_2 W + A * (1 + log |(discr F : ℝ)|)

def auxDef_4149 : Prop := auxDef_122 → weierstrassNumberFieldFinrankDef_42

def weierstrassNumberFieldFinrankDef_63 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (aux_sym_4971 W) ≤ (6 + δ) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C

def auxDef_4802 : Prop := auxDef_2601 → weierstrassNumberFieldFinrankDef_63

def weierstrassNumberFieldFinsetDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ W : WeierstrassCurve F, W.Δ ≠ 0 ∧ j = aux_sym_4971 W ∧ ∀ v ∉ S, aux_sym_708 v W = 0}.Finite

def auxDef_7578 : Prop := weierstrassNumberFieldFinrankDef_42 → weierstrassNumberFieldFinsetDef

def auxDef_3115 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (aux_sym_9553 ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

def auxDef_2113 : Prop := ∀ ε K : ℝ, NaturalInequalityAtInternal ε K → auxDef_3115 ε K

def auxDef_11964 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε)

def auxDef_12689 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → auxDef_3115 ε K → auxDef_11964 ε K

def auxDef_7166 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, auxDef_11964 ε K) → auxDef_1079

def auxDef_2696 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → aux_sym_1463 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (prodDef_40 x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

def auxDef_4039 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → auxDef_3115 ε K → auxDef_2696 ε K

def auxDef_9195 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, auxDef_2696 ε K) → auxDef_9751

def weierstrassDef_67 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

def weierstrassDef_56 (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (aux_sym_5228 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

def auxDef_2401 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → weierstrassDef_67 → auxDef_2696 ε K → weierstrassDef_56 ε K

def auxDef_8934 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, weierstrassDef_56 ε K) → weierstrassDef_55

def auxDef_5191 : Prop := weierstrassDef_55 → weierstrassDef_9

def auxDef_3876 : Prop := weierstrassDef_55 → weierstrassDef_29

section h_step_32996

variable {F : Type} [Field F] [NumberField F]

noncomputable def weierstrassDef_69 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  (aux_sym_7900 v W.Δ - aux_sym_708 v W) / 12

noncomputable def aux_sym_750 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  aux_sym_7900 v W.c₄ - 4 * weierstrassDef_69 v W

noncomputable def aux_sym_10348 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  aux_sym_7900 v W.c₆ - 6 * weierstrassDef_69 v W

noncomputable def aux_sym_3538 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  min (3 * aux_sym_750 v W) (min (2 * aux_sym_10348 v W) (aux_sym_708 v W + aux_sym_7900 v (1728 : F)))

end h_step_32996

def weierstrassNumberFieldDef_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F),
    W.Δ ≠ 0 → IsModelAtInternal v W W' → ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) → ∀ t : ℕ,
      DivAtInternal v W'.c₄ (4 * t) → DivAtInternal v W'.c₆ (6 * t) → DivAtInternal v (6 : F) t

open scoped Classical in
def auxDef_13143 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      aux_sym_3538 v W + (if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨
          v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1 then 1 else 0) ≤
        aux_sym_750 v W + aux_sym_10348 v W + aux_sym_164 v W + 4 * aux_sym_7900 v (6 : F)

def auxDef_4214 : Prop := weierstrassNumberFieldDef_13 → auxDef_13143

def weierstrassNumberFieldFinrankDef_29 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    logMinDisc_2 W ≤ ht (aux_sym_4971 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    3 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (aux_sym_4971 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    2 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (aux_sym_4971 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F + log 2

def weierstrassNumberFieldLogDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → (W.c₄ = 0 ∨ W.c₆ = 0) →
    logMinDisc_2 W ≤ 5 * logTameCond_2 W + 12 * log 6

def weierstrassNumberFieldFinrankDef_53 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) ≤
      (1 + ε) * (logTameCond_2 W + 8) + A * (1 + log |(discr F : ℝ)|)

def auxDef_5115 : Prop :=
  ∀ (d : ℕ) (ε A : ℝ), 0 < ε → ε < 1 / 5 → aux_sym_6738 d ε A → auxDef_13143 → weierstrassNumberFieldFinrankDef_29 → weierstrassNumberFieldLogDef_5 →
    weierstrassNumberFieldFinrankDef_53 d ε A

def weierstrassNumberFieldFinrankDef_4 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) ≤
      (1 + ε) * (logTameCond_2 W + 8 + log |(discr F : ℝ)| / d) + C

def auxDef_11261 : Prop :=
  ∀ (d : ℕ) (ε C : ℝ), 0 < ε → ε < 1 / 5 → SharpInequalityAtInternal d ε C → auxDef_13143 → weierstrassNumberFieldFinrankDef_29 →
    weierstrassNumberFieldLogDef_5 → weierstrassNumberFieldFinrankDef_4 d ε C

def auxDef_9956 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ A : ℝ, weierstrassNumberFieldFinrankDef_53 d ε A) → weierstrassNumberFieldFinrankDef_61 ∧ weierstrassNumberFieldFinrankDef_42

def auxDef_1374 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ C : ℝ, weierstrassNumberFieldFinrankDef_4 d ε C) →
    weierstrassNumberFieldFinrankDef_68 ∧ weierstrassNumberFieldFinrankDef_63

end AuxNs3019
