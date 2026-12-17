module
public import Proofs.NumberField.NumberFieldMvpolyLog

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def auxDef_6299 : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    auxDef_11912 a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)

def complexNormDef_6 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖auxDef_12327 t σ‖

def auxDef_12522 : Prop := auxDef_6299 → complexNormDef_6

def numberFieldDef_107 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      aux_sym_7900 v (auxDef_12327 t σ) + aux_sym_7900 v ((aux_sym_9553 (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        aux_sym_7900 v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * aux_sym_7900 v (6 : F)

def auxDef_13498 : Prop := auxDef_6299 → numberFieldDef_107

def numberFieldFinrankLogDef_33 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (aux_sym_9553 (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (auxDef_12327 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def auxDef_11015 : Prop := complexNormDef_6 → numberFieldDef_107 → auxDef_6299 → numberFieldFinrankLogDef_33

end aux_sym_5167.AuxNs2404
