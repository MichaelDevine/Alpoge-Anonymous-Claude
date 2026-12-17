module
public import Proofs.NumberField.NumberFieldFinrankIdeal6
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField8

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField IsDedekindDomain Module

def numberFieldFinrankDef_25 : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ ht x

def auxDef_10558 : Prop := aux_sym_5167.AuxNs5392.numberFieldDef_3 → numberFieldFinrankDef_25

def numberFieldFinrankDef_46 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def auxDef_3929 : Prop := auxDef_12059 1 → numberFieldFinrankDef_46

def numberFieldFinrankDef_31 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def auxDef_7750 : Prop := auxDef_12059 1 → numberFieldFinrankDef_31

def numberFieldFinsetSumDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset F) (x : F), (∀ z ∈ s, z ≠ 0) → x ≠ 0 →
    x ≠ 1 → (∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) →
      ∃ z ∈ s, v.valuation F z ≠ 1) →
    finrankIdealLogDef_6 x ≤ 2 * ∑ z ∈ s, ht z

def intermediateFieldNumberFieldFinrankDef_45 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def auxDef_5282 : Prop :=
  numberFieldFinsetSumDef → aux_sym_5167.AuxNs5392.AuxNs287 → numberFieldFinrankDef_25 → auxDef_12059 1 → intermediateFieldNumberFieldFinrankDef_45

def numberFieldAlgHomDef_4 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] (z : K),
    ht (algebraMap K F z) = ht z

def auxDef_11748 : Prop := numberFieldAlgHomDef_4 → intermediateFieldNumberFieldFinrankDef_45 → numberFieldFinrankDef_31

def auxDef_11529 : Prop := intermediateFieldNumberFieldFinrankDef_45 → numberFieldFinrankDef_46

end AuxNs3019
