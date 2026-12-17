import Proofs.NumberField.NumberFieldPlaceMvpoly101

noncomputable section

open NumberField Height Module Polynomial

namespace aux_sym_5167.aux_sym_7962

def intermediateFieldDerivationAlgHomDef : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ j : ℕ, ∃ f : K, f ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (auxDef_13294 D u) ^ (j + n + 3)

variable (d m r : ℕ) (ε B : ℝ)

def numberFieldFinrankLogDef_86 : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    diffHeight_2 y ≤ (1 + ε) * (primeSum_2 (placeDef_6 y) + Real.log |(NumberField.discr F : ℝ)|) + B

def numberFieldPolyFinrankDef_30 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      diffHeight_2 α / finrank F E ≤ (1 + ε) * (primeSum_2 {w | ¬ AuxNs6688 f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def finsetProdDef_35 : Prop := ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * aux_sym_6549 (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def polyComplexNormDef_17 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * aux_sym_8815 f * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * aux_sym_6549 f.leadingCoeff * min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) *
      aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε

def polyComplexNormDef_15 : Prop := ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * aux_sym_8815 f ^ (1 + ε)

def polyComplexNormDef_5 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    B / (aux_sym_8815 f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def mvpolyPolyEvalDef_4 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * aux_sym_6549 V * min (aux_sym_6549 f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * aux_sym_6549 (V * f.discr) ^ ε

def coeffDef_28 : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * aux_sym_6549 (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

def numberFieldPolyFinrankDef_32 : Prop := ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (diffHeight_2 α - aux_sym_2126 α / m) / finrank F E ≤
        (1 + ε) * (primeSum_2 {w | ¬ placeMvpolyPolyDef m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def mvpolyCoeffEvalDef_5 : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

def numberFieldFinrankLogDef_55 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : Fin d → F), Function.Injective y →
  diffHeight_2 y / finrank ℚ F ≤ (1 + ε) * (primeSum_2 (placeDef_6 y) / finrank ℚ F) +
    B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ B)

def auxDef_9775 : Prop := numberFieldFinrankLogDef_86 d r ε B ∧ numberFieldPolyFinrankDef_30 d r ε B ∧ finsetProdDef_35 d ε B ∧ polyComplexNormDef_17 d ε B ∧
  polyComplexNormDef_15 d ε B ∧ polyComplexNormDef_5 d ε B⁻¹ ∧ (∀ m, m ∣ d → d < m * (d - 2) → numberFieldPolyFinrankDef_32 d m r ε B) ∧
    (3 ≤ d → mvpolyPolyEvalDef_4 d ε B ∧ coeffDef_28 d ε B ∧ ∀ m, 0 < m → mvpolyCoeffEvalDef_5 d m ε B)

def AuxNs237 : Prop := ∀ g d : ℕ, d ≤ g → auxDef_9775 d g (1 / (g + 1)) (ack 16 (g + 5))

def auxDef_876 : Prop := ∀ g d : ℕ, d ≤ g → numberFieldFinrankLogDef_55 d (1 / (g + 1)) (ack 16 (g + 5))

theorem aux_lem_11871 : (AuxNs395 ↔ ∀ d r, ∀ ε > 0, ∃ B, numberFieldFinrankLogDef_86 d r ε B) ∧
    (numberFieldPolyFinrankDef ↔ ∀ d r, ∀ ε > 0, ∃ B, numberFieldPolyFinrankDef_30 d r ε B) ∧ (finsetProdDef ↔ ∀ d, ∀ ε > 0, ∃ B, finsetProdDef_35 d ε B) ∧
    (polyComplexNormDef_18 ↔ ∀ d, ∀ ε > 0, ∃ B, polyComplexNormDef_17 d ε B) ∧ (AuxNs4516 ↔ ∀ d, ∀ ε > 0, ∃ B, polyComplexNormDef_15 d ε B) ∧
    (AuxNs191 ↔ ∀ d, ∀ ε > 0, ∃ c > 0, polyComplexNormDef_5 d ε c) ∧ (mvpolyPolyEvalDef_3 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, mvpolyPolyEvalDef_4 d ε B) ∧
    (coeffDef_37 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, coeffDef_28 d ε B) ∧
    (numberFieldLogDef_17 ↔ ∀ d m r, m ∣ d → d < m * (d - 2) → ∀ ε > 0, ∃ B, numberFieldPolyFinrankDef_32 d m r ε B) ∧
    (mvpolyCoeffEvalDef ↔ ∀ d m, 3 ≤ d → 0 < m → ∀ ε > 0, ∃ B, mvpolyCoeffEvalDef_5 d m ε B) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end aux_sym_5167.aux_sym_7962
