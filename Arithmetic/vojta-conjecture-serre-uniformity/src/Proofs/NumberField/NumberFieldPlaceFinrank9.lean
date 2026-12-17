module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank4

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain Real Module aux_sym_4157 Height

def numberFieldPlaceDef_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(aux_sym_7900 v x : ℝ)) * aux_sym_4393 v

def numberFieldSumDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(aux_sym_7900 v x : ℝ)) * aux_sym_4393 v) ≤ logHeight₁ x

def numberFieldDef_121 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    aux_sym_7900 v x⁻¹ = -aux_sym_7900 v x

def numberFieldSumDef_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (aux_sym_7900 v x : ℝ) * aux_sym_4393 v) ≤ logHeight₁ x

def numberFieldFinrankLogDef_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def numberFieldFinrankLogDef_54 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def numberFieldDef_177 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v x ≠ 0}.Finite

def numberFieldFinrankSumDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      finrankIdealLogDef_6 x ≤ finrankSumDef_2 a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (aux_sym_7900 v x : ℝ) * aux_sym_4393 v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (aux_sym_7900 v (x - 1) : ℝ) * aux_sym_4393 v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(aux_sym_7900 v x : ℝ)) * aux_sym_4393 v)) / finrank ℚ F

def auxDef_13967 : Prop :=
  numberFieldSumDef_10 → numberFieldSumDef_13 → numberFieldFinrankLogDef_54 → numberFieldFinrankSumDef_8 → auxDef_2601 → numberFieldFinrankLogDef_37

def auxDef_7054 : Prop :=
  numberFieldSumDef_10 → numberFieldSumDef_13 → numberFieldFinrankLogDef_54 → numberFieldFinrankSumDef_8 → auxDef_122 → numberFieldFinrankLogDef_20

end aux_sym_5167.AuxNs1866
