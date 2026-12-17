module
public import Proofs.NumberField.NumberFieldFinrankComputable3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank23

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Module Height

def intermediateFieldNumberFieldFinrankDef_46 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) →
      IntermediateField.adjoin ℚ S = ⊤ → Real.log |(discr F : ℝ)| ≤ C d * J

def numberFieldFinrankDef_14 (g : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → 1 / (g d : ℝ) ≤ ht x

def intermediateFieldNumberFieldFinrankDef_16 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C d * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def numberFieldFinrankDef_24 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C d * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def numberFieldFinrankDef_35 (N : ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, N d ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def finsetSumDef_8 (B : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1)

def finsetSumDef_11 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (d + 1), (A e 0 + C e)

def auxDef_9745 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (5 + finsetSumDef_11 A C d + finsetSumDef_11 A C d * finsetSumDef_11 A C d * d)

def auxDef_12674 (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) : ℕ :=
  auxDef_9745 A C d * g d + auxDef_9745 A C d + 1

def auxDef_4580 : Prop := numberFieldFinrankDef_14 (finsetSumDef_8 auxDef_7222)

def auxDef_1960 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, aux_sym_6738 d (1 / (n + 1)) (A d n)) →
    intermediateFieldNumberFieldFinrankDef_46 C →
      numberFieldFinrankDef_24 (auxDef_12674 A C (finsetSumDef_8 auxDef_7222))

def auxDef_605 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, aux_sym_6738 d (1 / (n + 1)) (A d n)) →
    intermediateFieldNumberFieldFinrankDef_46 C →
      numberFieldFinrankDef_35 (auxDef_12674 A C (finsetSumDef_8 auxDef_7222))

def computableDef_77 : Prop :=
  Computable (finsetSumDef_8 auxDef_7222) ∧
    ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Computable₂ A → Computable C →
      Computable (auxDef_12674 A C (finsetSumDef_8 auxDef_7222))

def auxDef_8138 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, numberFieldFinrankDef_78 B → numberFieldFinrankDef_14 (finsetSumDef_8 B)

def auxDef_2576 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ), (∀ d, 0 < g d) → numberFieldFinsetSumDef →
    intermediateFieldNumberFieldFinrankDef_46 C → numberFieldFinrankDef_14 g → (∀ d n : ℕ, aux_sym_6738 d (1 / (n + 1)) (A d n)) →
      intermediateFieldNumberFieldFinrankDef_16 (auxDef_12674 A C g)

def auxDef_2646 : Prop :=
  ∀ C : ℕ → ℕ, numberFieldAlgHomDef_4 → intermediateFieldNumberFieldFinrankDef_16 C → numberFieldFinrankDef_24 C

def auxDef_301 : Prop :=
  ∀ C : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_16 C → numberFieldFinrankDef_35 C

end AuxNs3019
