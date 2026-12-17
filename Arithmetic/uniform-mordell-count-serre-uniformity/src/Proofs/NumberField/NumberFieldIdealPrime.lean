import Proofs.NumberField.NumberFieldComputableCard2

namespace aux_sym_5167.E.AuxNs377
open NumberField IsDedekindDomain

def coprimeLogDef_3 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → aux_sym_4157.ht ((a : ℚ) / c) = Real.log c

def idealPrimeDef_4 : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def idealDef_58 : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def coprimeLogDef : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    aux_sym_4157.finrankIdealLogDef_6 ((a : ℚ) / c) ≤ Real.log (aux_sym_4157.aux_sym_9553 (a * b * c))

def auxDef_10982 : Prop := idealPrimeDef_4 → idealDef_58 → coprimeLogDef

def auxDef_5866 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → aux_sym_4157.aux_sym_6738 d ε A → aux_sym_4157.aux_sym_6738 d ε A'

def auxDef_7632 : Prop :=
  coprimeLogDef_3 → coprimeLogDef → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → aux_sym_4157.aux_sym_6738 1 ε A → aux_sym_4157.NaturalInequalityAtInternal ε ((3 ^ A : ℕ) : ℝ)

end aux_sym_5167.E.AuxNs377
