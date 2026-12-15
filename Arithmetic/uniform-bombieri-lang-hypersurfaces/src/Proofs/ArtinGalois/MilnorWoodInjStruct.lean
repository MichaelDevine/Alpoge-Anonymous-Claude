import Proofs.WittSubspace.MilnorWoodCombinatoricsGraphEq

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic2.MilnorWood

def InjValStruct : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ j : ℕ, ∃ f : K, f ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (matrixLinearDef_1496 D u) ^ (j + n + 3)

variable (d m r : ℕ) (ε B : ℝ)

def DiscrFinrankLogStruct36 : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    diffHeight y ≤ (1 + ε) * (primeSum (IsFinPlaceAbsExistsPred y) + Real.log |(NumberField.discr F : ℝ)|) + B

def DiscrFinrankLogStruct18 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      diffHeight α / finrank F E ≤ (1 + ε) * (primeSum {w | ¬ ArtinGaloisNs3078 f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def IsInjAbsProdLePred : Prop := ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * sum_mem_of_ideal_lem_10 (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def IsDiscrNatDegNormNeZeroPred4 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * sum_mem_of_ideal_lem_10 f.leadingCoeff * min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) *
      sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε

def IsDiscrNatDegNormNeZeroPred2 : Prop := ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * discrNatDegAbsDef f ^ (1 + ε)

def IsDiscrNatDegNormNeZeroPred : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    B / (discrNatDegAbsDef f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def IsMvpolyPolyDiscrNeZeroPred2 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε

def IsMvpolyPolyCoprimeNeZeroPred : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

def DiscrFinrankLogStruct20 : Prop := ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (diffHeight α - convex_measure_eq_lem_1400 α / m) / finrank F E ≤
        (1 + ε) * (primeSum {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def IsMvpolyPolyCoprimeNeZeroPred2 : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

def DiscrFinrankLogStruct16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : Fin d → F), Function.Injective y →
  diffHeight y / finrank ℚ F ≤ (1 + ε) * (primeSum (IsFinPlaceAbsExistsPred y) / finrank ℚ F) +
    B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ B)

def IsArtinGaloisLePred120 : Prop := DiscrFinrankLogStruct36 d r ε B ∧ DiscrFinrankLogStruct18 d r ε B ∧ IsInjAbsProdLePred d ε B ∧ IsDiscrNatDegNormNeZeroPred4 d ε B ∧
  IsDiscrNatDegNormNeZeroPred2 d ε B ∧ IsDiscrNatDegNormNeZeroPred d ε B⁻¹ ∧ (∀ m, m ∣ d → d < m * (d - 2) → DiscrFinrankLogStruct20 d m r ε B) ∧
    (3 ≤ d → IsMvpolyPolyDiscrNeZeroPred2 d ε B ∧ IsMvpolyPolyCoprimeNeZeroPred d ε B ∧ ∀ m, 0 < m → IsMvpolyPolyCoprimeNeZeroPred2 d m ε B)

def CoreArithmeticNs120 : Prop := ∀ g d : ℕ, d ≤ g → IsArtinGaloisLePred120 d g (1 / (g + 1)) (ack 16 (g + 5))

def IsArtinGaloisIffPred8 : Prop := ∀ g d : ℕ, d ≤ g → DiscrFinrankLogStruct16 d (1 / (g + 1)) (ack 16 (g + 5))

theorem mvpoly_poly_exists_lem_122 : (PointBounds ↔ ∀ d r, ∀ ε > 0, ∃ B, DiscrFinrankLogStruct36 d r ε B) ∧
    (IsDiscrFinrankLogExistsPred ↔ ∀ d r, ∀ ε > 0, ∃ B, DiscrFinrankLogStruct18 d r ε B) ∧ (IsInjAbsProdExistsPred ↔ ∀ d, ∀ ε > 0, ∃ B, IsInjAbsProdLePred d ε B) ∧
    (IsDiscrNatDegNormExistsPred4 ↔ ∀ d, ∀ ε > 0, ∃ B, IsDiscrNatDegNormNeZeroPred4 d ε B) ∧ (CombinatoricsGraphNs716 ↔ ∀ d, ∀ ε > 0, ∃ B, IsDiscrNatDegNormNeZeroPred2 d ε B) ∧
    (Roth ↔ ∀ d, ∀ ε > 0, ∃ c > 0, IsDiscrNatDegNormNeZeroPred d ε c) ∧ (IsMvpolyPolyDiscrExistsPred6 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, IsMvpolyPolyDiscrNeZeroPred2 d ε B) ∧
    (IsLogCoeffNatDegExistsPred ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, IsMvpolyPolyCoprimeNeZeroPred d ε B) ∧
    (IsDiscrFinrankLogExistsPred16 ↔ ∀ d m r, m ∣ d → d < m * (d - 2) → ∀ ε > 0, ∃ B, DiscrFinrankLogStruct20 d m r ε B) ∧
    (IsMvpolyPolyCoprimeExistsPred ↔ ∀ d m, 3 ≤ d → 0 < m → ∀ ε > 0, ∃ B, IsMvpolyPolyCoprimeNeZeroPred2 d m ε B) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end Arithmetic2.MilnorWood
