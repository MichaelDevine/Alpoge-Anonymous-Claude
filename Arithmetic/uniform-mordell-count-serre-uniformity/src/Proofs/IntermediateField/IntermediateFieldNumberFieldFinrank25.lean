module
public import Proofs.NumberField.NumberFieldMvpolyFinrank125

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

def logDef_112 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAtInternal n ε C) → ∀ (a b X Y : ℤ) (d : ℕ),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → aux_sym_1463 a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 →
      log (max |(X : ℝ)| ((d : ℝ) ^ 2)) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        4 * (1 + ε) * (log (prodDef_40 a (4 * a ^ 3 + 27 * b ^ 2)) + log (aux_sym_9553 d) + 100) + 4 * C

def logDef_33 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAtInternal n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → log (max |(x : ℝ)| 1) ≤
      (23 / 6 + 4 * ε) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) + 420 * (1 + ε) + 4 * C

def auxDef_12575 {K : Type} [Field K] (t : Fin 4 → K) (i : Fin 4) : K :=
  (t (i + 1) - t (i + 2)) / (t (i + 3) - t (i + 2))

def complexNormProdDef_2 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 a x y t →
    max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) * max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤
      128 * ∏ i, max ‖t (i + 1) - t (i + 2)‖ ‖t (i + 3) - t (i + 2)‖

def numberFieldSumDef_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b X Y : ℤ) (d : ℕ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → aux_sym_1463 a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 → auxDef_11912 ((a * d ^ 4 : ℤ) : F) X Y t →
    ∀ v : HeightOneSpectrum (𝓞 F),
      ∑ i, min (aux_sym_7900 v (t (i + 1) - t (i + 2))) (aux_sym_7900 v (t (i + 3) - t (i + 2))) ≤
        2 * aux_sym_7900 v (d : F) + 4 * aux_sym_7900 v ((aux_sym_9553 (Int.gcd a b) : ℕ) : F) + 12 * aux_sym_7900 v (6 : F)

def numberFieldFinrankIdealDef_36 : Prop :=
  auxDef_6299 → numberFieldFinrankPrimeDef_8 → complexNormProdDef_2 → numberFieldSumDef_14 →
    (∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
        log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (aux_sym_9553 m) + 80)) → logDef_112

def auxDef_12211 : Prop := logDef_112 → logDef_33

def logDef_31 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAtInternal n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b →
      log (max |(x : ℝ)| 1) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        3 * (1 + ε) * (log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + 150) + 4 * C

def numberFieldFinrankIdealDef_34 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (aux_sym_9553 m) + 80)

open scoped Classical in
def intermediateFieldNumberFieldPrimeDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
    (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 → ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 → aux_sym_7900 v (p : F) = 2 ∧
      (Finset.univ.filter fun i : Fin 4 => v.valuation F (auxDef_12575 t i) ≠ 1 ∨
        v.valuation F (auxDef_12575 t i - 1) ≠ 1).card = 2 ∧
      ∀ i, min (aux_sym_7900 v (t (i + 1) - t (i + 2))) (aux_sym_7900 v (t (i + 3) - t (i + 2))) = 0

def auxDef_3474 : Prop :=
  auxDef_6299 → numberFieldFinrankPrimeDef_8 → complexNormProdDef_2 → numberFieldFinrankIdealDef_34 → intermediateFieldNumberFieldPrimeDef →
    logDef_31

end AuxNs3019
