module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module
open scoped Classical

def auxDef_14068 (k : ℕ) (a b : ℤ) : ℕ :=
  if b = 1 then 12 else if k = 2 ∧ a = 1 then 16 else if k = 2 ∧ a = 2 then 8 else 0

noncomputable def numberFieldDef_29 {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F)
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.valuation F (m : F) = 1 ∧ 0 ≤ aux_sym_7900 v x then auxDef_14068 k (aux_sym_7900 v x) (aux_sym_7900 v (x - 1728)) else 0

def AuxNs2670 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (φ j : L) (p : ℕ) (g : HeightOneSpectrum (𝓞 L) → ℕ),
    φ ≠ 0 → 1 ≤ p → (∀ w, 3 * min 0 (aux_sym_7900 w j) - 144 * aux_sym_7900 w (p : L) + g w ≤ aux_sym_7900 w φ) →
    (∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) →
      (∑ᶠ w, (g w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ 3 * ht j + 444 * log p

def auxDef_9910 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c₄ c₆ Δ y : L) (k : ℕ),
    1728 * Δ = c₄ ^ 3 - c₆ ^ 2 → Δ ≠ 0 → y ≠ 0 → w.valuation L 6 = 1 → 0 ≤ aux_sym_7900 w (c₄ ^ 3 / Δ) →
    (k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ aux_sym_7900 w Δ) → 0 ≤ aux_sym_7900 w (y ^ 24 / Δ ^ (2 * k)) →
      (auxDef_14068 k (aux_sym_7900 w (c₄ ^ 3 / Δ)) (aux_sym_7900 w (c₄ ^ 3 / Δ - 1728)) : ℤ) ≤ aux_sym_7900 w (y ^ 24 / Δ ^ (2 * k))

def AuxNs4033 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime],
    IsCyclotomicExtension {p} F L → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.under (𝓞 F) = v.asIdeal → v.valuation F (p : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1

def AuxNs4981 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F), w.asIdeal.under (𝓞 F) = v.asIdeal →
      aux_sym_7900 w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * aux_sym_7900 v x

def numberFieldFinrankIdealDef_43 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F) (m k : ℕ),
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
    (∑ᶠ v, (numberFieldDef_29 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ w, (numberFieldDef_29 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L

def numberFieldFinrankIdealDef_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (m : ℕ), 1 ≤ m →
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (aux_sym_7900 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ ht x ∧
      ht (x - 1728) ≤ ht x + log 3456 ∧
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ log m

def weierstrassNumberFieldFinrankDef_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ), W.Δ ≠ 0 → 3 ≤ p →
    (k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ aux_sym_7900 v (aux_sym_4971 W) → (3 : ℤ) ∣ aux_sym_7900 v W.Δ) →
    finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 1 / p * ht (aux_sym_4971 W) + log p →
    (∑ᶠ v, (numberFieldDef_29 (6 * p) k (aux_sym_4971 W) v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      3 * ht (aux_sym_4971 W) + 444 * log p →
      finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤ (23 / 24 + 1 / p) * ht (aux_sym_4971 W) + 50 * log p

def AuxNs6317 : Prop := numberFieldFinrankIdealDef_27 → weierstrassNumberFieldFinrankDef_23

def AuxNs4640 : Prop :=
  AuxNs2670 → auxDef_9910 → AuxNs4033 → AuxNs4981 → numberFieldFinrankIdealDef_43 → weierstrassNumberFieldFinrankDef_23 →
    auxDef_9897

end aux_sym_5167.AuxNs105.aux_sym_66
