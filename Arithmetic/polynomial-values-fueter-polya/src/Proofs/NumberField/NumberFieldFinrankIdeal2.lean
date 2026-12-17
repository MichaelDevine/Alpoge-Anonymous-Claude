module
public import Proofs.NumberField.NumberFieldMvpolyFinset5

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def complexNormDef_9 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖auxDef_12327 t σ‖

def auxDef_10896 : Prop := auxDef_6299 → complexNormDef_9

def numberFieldFinrankLogDef_12 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (aux_sym_9553 (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (auxDef_12327 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def auxDef_7087 : Prop := complexNormDef_9 → numberFieldDef_107 → auxDef_6299 → numberFieldFinrankLogDef_12 9

def numberFieldFinrankIdealDef_18 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 (a : F) x y t →
      Function.Injective t ∧
      idealLogSumDef_2 (auxDef_4462 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      sumDef_78 (auxDef_4462 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def auxDef_8047 : Prop := auxDef_6299 → numberFieldFinrankIdealDef_18 50400

def numberFieldFinrankIdealDef_37 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (aux_sym_9553 m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)

end aux_sym_5167.AuxNs2404.AuxNs3439
