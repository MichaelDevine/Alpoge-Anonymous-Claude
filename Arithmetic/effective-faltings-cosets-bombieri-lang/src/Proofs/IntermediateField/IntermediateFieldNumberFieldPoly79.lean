module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs3808

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157 IntermediateField

open scoped Classical in
def aux_sym_7231 (z : ℂ) : ℝ :=
  if h : IsAlgebraic ℚ z then
    haveI : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
    haveI : NumberField ℚ⟮z⟯ := ⟨⟩
    ht (IntermediateField.AdjoinSimple.gen ℚ z)
  else 0

def polyEvalDef_28 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def polyEvalDef_34 : Prop :=
  ∃ M : ℕ, ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def auxDef_2217 : Prop := auxDef_11699 → polyEvalDef_28

def auxDef_13479 : Prop := auxDef_11699 → polyEvalDef_34

def auxDef_652 : Prop := polyEvalDef_28 → polyEvalDef_34

def AuxStruct30 : Prop :=
  ∀ f : ℚ[X], f ≠ 0 → ∃ (c : ℤ) (s : ℚ) (g : ℤ[X]), Squarefree c ∧ s ≠ 0 ∧ g.IsPrimitive ∧
    f = Polynomial.C ((c : ℚ) * s ^ 2) * g.map (Int.castRingHom ℚ)

def polyEvalDef_31 : Prop :=
  ∀ (r J : ℕ) (c : ℤ) (g : ℤ[X]), Squarefree c → g.IsPrimitive → g.natDegree ≤ r → r < J →
    (∀ i : ℕ, i < J → IsSquare (c * g.eval (i : ℤ))) → c ∣ (r.factorial : ℤ)

def auxDef_8927 : Prop :=
  ∀ c m : ℤ, m ≠ 0 → IsSquare (c * m) → primeDef_137 c m

def polyDef_110 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable → g.discr ≠ 0

def polyComplexLogDef_3 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
      (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure

def polyComplexLogDef_4 : Prop :=
  ∀ g : ℤ[X], g.IsPrimitive → g ≠ 0 →
    Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((g.natDegree : ℝ) + 1) *
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun z => ((minpoly ℚ z).natDegree : ℝ) * aux_sym_7231 z).sum

def numberFieldPolyExpDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (i D : ℤ)
      (v : HeightOneSpectrum (𝓞 F)), aeval x g = 0 → g.leadingCoeff * g.discr ∣ D →
    g.eval i ≠ 0 → primeDef_137 D (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (D : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def numberFieldPolyLogDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (J : ℕ) (D : ℤ), D ≠ 0 →
    g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ primeDef_137 D (g.eval (i : ℤ))) →
      logSumDef_13 (polyFinsetProdDef_9 J) x ≤
        Real.log |(D : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def auxDef_6131 : Prop :=
  numberFieldDef_93 → numberFieldLogDef_6 → numberFieldPolyExpDef_3 → numberFieldPolyLogDef_6

def numberFieldPolyFinrankDef_45 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (g : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ primeDef_137 D (g.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def auxDef_8150 : Prop :=
  auxDef_11699 → polyDef_52 → numberFieldPolyLogDef_6 → numberFieldLogDef_20 → numberFieldLogDef_11 →
    numberFieldPolyFinrankDef_45

def auxDef_5360 : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, r < J ∧ ∃ B : ℝ, ∀ (g : ℤ[X]) (c : ℤ), g.IsPrimitive → g.natDegree ≤ r →
    g.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ primeDef_137 c (g.eval (i : ℤ))) →
      (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B

def auxDef_10597 : Prop :=
  numberFieldPolyFinrankDef_45 → polyComplexLogDef_4 → polyComplexLogDef_3 → intermediateFieldNumberFieldFinrankDef_28 → numberFieldDef_232 →
    auxDef_5360

def auxDef_9237 : Prop :=
  auxDef_5360 → AuxStruct30 → polyEvalDef_31 → auxDef_8927 →
    polyDef_110 → polyEvalDef_28

end AuxNs3019.AuxNs3808
