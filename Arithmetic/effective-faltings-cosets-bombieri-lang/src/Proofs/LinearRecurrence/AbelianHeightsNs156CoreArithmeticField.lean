module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldAbelianHeightsField
public import Proofs.ArtinGalois.PolynomialRingsNs1300ArtinGalois1076

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

def CoreArithmeticFieldNs10 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def CoreArithmeticFieldNs32 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → ¬ ∀ i : ℕ, i < M r → IsPrimeDvdPred22 (f.eval (i : ℤ))

def CoreArithmeticFieldNs16 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M r, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def CoreArithmeticFieldNs40 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def CoreArithmeticFieldNs6 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def CoreArithmeticFieldNs2 (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def linearRecurrenceDef_162 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := core_arithmetic_le_lem_1038 (IsAbsExistsPred38 C) 5

def IsLinearRecurrenceLePred4 (G : ℕ → ℕ) : Prop :=
  ∀ g d J : ℕ, d ≤ g → J ≤ g → CoreArithmeticNs12 (prodDef_96 J) d 1 fun L => L / d + (G g : ℝ)

def IsLinearRecurrenceEqPred124 : Prop := ∀ G G', Lift G G' → IsSeparableLePred G → IsLinearRecurrenceLePred4 G'

def IsDiscrFinrankLogNeZeroPred4 (G : ℕ → ℕ) : Prop :=
  ∀ (g J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → J ≤ g →
    ∀ (p : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → p.leadingCoeff * p.discr ∣ D → aeval x p = 0 →
    (∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0 ∧ IsPrimeDvdPred24 D (p.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + G g

def IsLinearRecurrenceEqPred26 : Prop := ∀ G G', Lift G G' → IsLinearRecurrenceLePred4 G → IsDiscrFinrankLogNeZeroPred4 G'

def IsDiscrNatDegNeZeroPred2 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → p.natDegree ≤ r → p.discr ≠ 0 → c ≠ 0 →
    c ∣ (r.factorial : ℤ) → (∀ i : ℕ, i < G r → p.eval (i : ℤ) ≠ 0 ∧
      IsPrimeDvdPred24 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))) →
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ G r

def IsLinearRecurrenceEqPred80 : Prop := ∀ G G', Lift G G' → IsDiscrFinrankLogNeZeroPred4 G → IsDiscrNatDegNeZeroPred2 G'

def IsDiscrNatDegNeZeroPred (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → 1 ≤ p.natDegree → p.natDegree ≤ r →
    p.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) → ¬ ∀ i : ℕ, i < G r → p.eval (i : ℤ) = 0 ∨
      IsPrimeDvdPred24 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))

def IsLinearRecurrenceEqPred18 : Prop := ∀ G G', Lift G G' → IsDiscrNatDegNeZeroPred2 G → IsDiscrNatDegNeZeroPred G'

def IsLinearRecurrenceEqPred66 : Prop :=
  ∀ G, IsDiscrNatDegNeZeroPred G → CoreArithmeticFieldNs32 G ∧ CoreArithmeticFieldNs10 (G 2)

def IsLinearRecurrenceEqPred180 : Prop := ∀ G, IsDiscrNatDegNeZeroPred G → CoreArithmeticFieldNs16 G

def IsLinearRecurrenceEqPred156 : Prop :=
  ∀ G G', Lift G G' → IsDiscrNatDegNeZeroPred G → CoreArithmeticFieldNs40 G' ∧ CoreArithmeticFieldNs2 (G' 3)

end Corollaries.AbelianHeightsNs156
