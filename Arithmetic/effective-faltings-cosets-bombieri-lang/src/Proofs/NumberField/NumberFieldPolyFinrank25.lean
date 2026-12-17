module
public import Proofs.NumberField.NumberFieldMvpolyPoly81
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly79

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

def AuxNs2490 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def AuxNs5176 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → ¬ ∀ i : ℕ, i < M r → primeDef_135 (f.eval (i : ℤ))

def AuxNs2961 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M r, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def AuxNs5601 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def AuxNs1816 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def AuxNs1234 (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def auxDef_10037 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := aux_sym_1745 (auxDef_780 C) 5

def auxDef_2582 (G : ℕ → ℕ) : Prop :=
  ∀ g d J : ℕ, d ≤ g → J ≤ g → AuxNs36 (polyFinsetProdDef_9 J) d 1 fun L => L / d + (G g : ℝ)

def auxDef_7368 : Prop := ∀ G G', Lift G G' → polyDef_9 G → auxDef_2582 G'

def numberFieldPolyFinrankDef_47 (G : ℕ → ℕ) : Prop :=
  ∀ (g J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → J ≤ g →
    ∀ (p : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → p.leadingCoeff * p.discr ∣ D → aeval x p = 0 →
    (∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0 ∧ primeDef_137 D (p.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + G g

def auxDef_1442 : Prop := ∀ G G', Lift G G' → auxDef_2582 G → numberFieldPolyFinrankDef_47 G'

def polyComplexEvalDef_4 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → p.natDegree ≤ r → p.discr ≠ 0 → c ≠ 0 →
    c ∣ (r.factorial : ℤ) → (∀ i : ℕ, i < G r → p.eval (i : ℤ) ≠ 0 ∧
      primeDef_137 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))) →
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ G r

def auxDef_5097 : Prop := ∀ G G', Lift G G' → numberFieldPolyFinrankDef_47 G → polyComplexEvalDef_4 G'

def polyEvalDef_13 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → 1 ≤ p.natDegree → p.natDegree ≤ r →
    p.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) → ¬ ∀ i : ℕ, i < G r → p.eval (i : ℤ) = 0 ∨
      primeDef_137 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))

def auxDef_1183 : Prop := ∀ G G', Lift G G' → polyComplexEvalDef_4 G → polyEvalDef_13 G'

def auxDef_4395 : Prop :=
  ∀ G, polyEvalDef_13 G → AuxNs5176 G ∧ AuxNs2490 (G 2)

def auxDef_10769 : Prop := ∀ G, polyEvalDef_13 G → AuxNs2961 G

def auxDef_9100 : Prop :=
  ∀ G G', Lift G G' → polyEvalDef_13 G → AuxNs5601 G' ∧ AuxNs1234 (G' 3)

end AuxNs3019.AuxNs1893
