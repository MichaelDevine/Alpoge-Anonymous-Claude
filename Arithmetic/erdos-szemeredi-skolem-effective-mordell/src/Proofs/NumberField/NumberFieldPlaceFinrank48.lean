module
public import Proofs.NumberField.NumberFieldPlaceFinrank40

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldDef_78 {K : Type} [Field K] [NumberField K] (a : K) : ℝ := aux_sym_9179 ![a]

def numberFieldDef_235 {K : Type} [Field K] [NumberField K] (u w : K) : ℝ := placeFinrankIdealDef_2 ![1, u, w]

def numberFieldPlaceFinrankDef_13 {K : Type} [Field K] [NumberField K] (a : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

def finsetDef_140 (A : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def numberFieldFinrankDef_97 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (a : K),
    numberFieldDef_78 a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    aux_decl_372 x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

def numberFieldLogDef_29 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    numberFieldDef_78 (a * b) ≤ numberFieldDef_78 a + numberFieldDef_78 b ∧
      numberFieldDef_78 (a + b) ≤ numberFieldDef_78 a + numberFieldDef_78 b + Real.log 2

def numberFieldDef_67 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (i : ℤ), numberFieldDef_78 (a ^ i) = |(i : ℝ)| * numberFieldDef_78 a

def numberFieldDef_123 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 →
    numberFieldDef_78 (x i / x j) ≤ aux_decl_372 x

def numberFieldDef_104 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K), a ≠ 0 → numberFieldPlaceFinrankDef_13 a ≤ 2 * numberFieldDef_78 a

def auxDef_12450 : Prop := numberFieldLogDef_29 ∧ numberFieldDef_67 ∧ numberFieldDef_123 ∧ numberFieldDef_104

def auxDef_10912 : Prop := numberFieldFinrankDef_97 → numberFieldLogDef_29
def auxDef_2759 : Prop := numberFieldFinrankDef_97 → numberFieldDef_67
def auxDef_2126 : Prop := numberFieldFinrankDef_97 → numberFieldDef_123
def auxDef_1782 : Prop := numberFieldFinrankDef_97 → numberFieldDef_104

def auxDef_8916 (A : ℕ → ℕ → ℕ → ℕ) : Prop := auxDef_7604 A → numberFieldFinrankLogDef_91 A

def auxDef_14052 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, numberFieldPlaceFinrankDef_78 → finsetCardSumDef_21 → auxDef_8916 A

end aux_sym_5167.AuxNs191.AuxNs380
