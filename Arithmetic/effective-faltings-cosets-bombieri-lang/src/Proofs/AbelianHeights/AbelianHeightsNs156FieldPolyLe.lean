module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs262CombinatoricsGraphEq
public import Proofs.PolynomialRings.CorollariesPolynomialRingsNe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Module MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm CombinatoricsGraphPointsNs

section Field

variable {F : Type} [Field F] {d : ℕ}

def IsPolyLePred [NumberField F] (g : ℕ) (f : CombinatoricsGraphPointsNs F d) : Prop :=
  d ≤ g ∧ ∀ e, AbelianHeightsFieldNs4 g (f.form e)

def IsCoprimeSeparablePolyLtPred (f : CombinatoricsGraphPointsNs F d) (β : F) (i : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ P.Separable ∧ P ∣ polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) ∧
    ∀ s < i, IsCoprime P (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s))

end Field

def CoreArithmeticFieldNs46 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F) (β : F), 2 ≤ d → IsPolyLePred g f → ht β ≤ g →
    α ≠ 0 → ¬ f.IsAbelianHeightsExistsPred256 α → f.IsMvpolyPolyAbsExistsPred44 β →
      ∀ n ≥ n₀, ∃ v, f.IsPrimeSpectrumNePred α β n v

def CoreArithmeticFieldNs22 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F) (β : F), 2 ≤ d → IsPolyLePred g f → ht β ≤ g →
    α ≠ 0 → ¬ f.IsAbelianHeightsExistsPred256 α → f.IsPrimeSpectrumAbsExistsPred2 β →
      ∀ n ≥ n₀, ∃ v, f.IsPrimeSpectrumNePred α β n v ∧ IsPrimeSpectrumValPrimeSpectrumLePred v β (f.zmodZmodDef_10 α n)

def CoreArithmeticFieldNs24 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → CoreArithmeticFieldNs46 F g (B g)

def CoreArithmeticFieldNs42 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → CoreArithmeticFieldNs22 F g (B g)

def CoreArithmeticFieldNs (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], AbelianHeightsFieldNs2 g F →
    CoreArithmeticFieldNs46 F g (B g) ∧ CoreArithmeticFieldNs22 F g (B g)

def CoreArithmeticFieldNs36 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : Polynomial ℤ) (α : ℤ), AbelianHeightsFieldNs8 g f → 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∀ n ≥ B g, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def abelianHeightsDef_544 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := core_arithmetic_le_lem_1038 (jump (jump (IsAbsExistsPred38 A))) 9

def IsMvpolyPolyEqPred74 : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F),
    P.IsHomogeneous n → AbelianHeightsFieldNs4 g P → MatrixLinearNs1500 g (polynomial_rings_eq_of_mvpoly_poly_lem_1040 P)

def IsMvpolyPolySumExistsPred8 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d), 1 ≤ d →
    IsPolyLePred g f → ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F,
      (∀ a, (q a).IsHomogeneous (d - 1) ∧ AbelianHeightsFieldNs4 (G g) (q a)) ∧
        ∀ k, ∑ j, q (k, j) * f.form j = X k ^ (d - 1 + d)

def IsAbelianHeightsEqPred188 : Prop :=
  ∀ G G', Lift G G' → IsMvpolyPolyEqPred74 → IsNatDegExistsPred20 G → IsMvpolyPolySumExistsPred8 G'

def IsAbelianHeightsLePred116 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d), 1 ≤ d →
    IsPolyLePred g f → ∀ x : Fin 2 → F, d * primeSpectrumLogHeightFinrankDef x ≤ primeSpectrumLogHeightFinrankDef (f.apply x) + G g

def IsAbelianHeightsEqPred228 : Prop :=
  ∀ G G', Lift G G' → MvpolyPolyFinrankStruct50 → IsMvpolyPolySumExistsPred8 G → IsAbelianHeightsLePred116 G'

def IsFinrankSumNeZeroPred2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F),
    finrank ℚ F ≤ g → 2 ≤ d → IsPolyLePred g f → α ≠ 0 → ¬ f.IsAbelianHeightsExistsPred256 α → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α m) ≤ primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α N) + N * G g ∧
        (G g ≤ N → (2 : ℝ) ^ (N - G g) ≤ primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α N))

def IsAbelianHeightsEqPred442 : Prop := ∀ G G', Lift G G' → IsAbelianHeightsLePred116 G → MatrixLinearStruct260 G → IsFinrankSumNeZeroPred2 G'

def PrimeSpectrumSumStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : ℕ → Fin 2 → F) (β : F) (N : ℕ),
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      primeSpectrumIdealNormIdealDef_10 T ≤ ∑ m ∈ Finset.range N, primeSpectrumLogHeightFinrankDef (x m) + N * (ht β + 1) ∧
        ∀ v ∉ T, ∀ m < N, x m 0 ≠ β * x m 1 → ¬ SchemesCurvesNs516 v β (x m)

def SurjCardStruct2 : Prop :=
  ∀ (P : Type) (Φ : P → P) (β : P), Function.Surjective Φ →
    (∀ y₁ y₂ y₃, CombinatoricsGraphNs262.IsCombinatoricsGraphEqPred2 Φ y₁ → CombinatoricsGraphNs262.IsCombinatoricsGraphEqPred2 Φ y₂ →
      CombinatoricsGraphNs262.IsCombinatoricsGraphEqPred2 Φ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → False) →
    (∃ γ, Φ^[2] γ = β ∧ γ ≠ β) → ∀ D : ℕ, ∃ i ≤ D + 4, ∃ S : Finset P,
      (∀ p ∈ S, CombinatoricsGraphNs262.CombinatoricsGraphNs644 Φ β i p) ∧ D ≤ S.card

def PolyNatDegStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F), 2 ≤ d →
    f.IsMvpolyPolyAbsExistsPred44 β → ∃ i ≤ 10, ∃ P : Polynomial F, 5 ≤ P.natDegree ∧ IsCoprimeSeparablePolyLtPred f β i P

def IsAbelianHeightsEqPred1120 : Prop := SurjCardStruct2 → PolyNatDegStruct10

def AbelianHeightsStruct30 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F), 2 ≤ d →
    f.IsPrimeSpectrumAbsExistsPred2 β → ∀ i : ℕ, ∃ x : Fin 2 → AlgebraicClosure F, x ≠ 0 ∧
      f.IsDerivExistsPred10 β i x ∧ ∀ s < i, aeval x (f.mvpolyPolyDef_956 β s) ≠ 0

def CardStruct78 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F), 2 ≤ d →
    f.IsPrimeSpectrumAbsExistsPred2 β → ∃ i ≤ 8 * d + 12, ∃ s : Finset (AlgebraicClosure F),
      8 ≤ s.card ∧ ∀ a ∈ s, f.IsDerivNeZeroPred β i a

def IsAbelianHeightsEqPred1102 : Prop := AbelianHeightsStruct30 → CardStruct78

def PolyCoprimeCardStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F) (i : ℕ)
    (s : Finset (AlgebraicClosure F)), s.Nonempty → (∀ a ∈ s, f.IsDerivNeZeroPred β i a) →
      ∃ P Q : Polynomial F, s.card ≤ P.natDegree ∧ IsCoprimeSeparablePolyLtPred f β i P ∧
        polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) = P * Q ∧ IsCoprime P Q

def AbelianHeightsStruct14 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F) (i : ℕ), 1 ≤ d →
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) ≠ 0

def IsAbelianHeightsLePred26 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F) (i : ℕ),
    IsPolyLePred g f → ht β ≤ g → i ≤ g →
      MatrixLinearNs1500 (G g) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i)) ∧ MatrixLinearNs1500 (G g) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 1))

def IsAbelianHeightsEqPred288 : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyEqPred74 → IsMvpolyPolyEqPred24 G → IsAbelianHeightsLePred26 G'

def IsPolyPrimeSpectrumValExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F) (i : ℕ)
    (P : Polynomial F), 1 ≤ d → IsPolyLePred g f → ht β ≤ g → i ≤ g → IsCoprimeSeparablePolyLtPred f β i P →
      MatrixLinearNs1500 (G g) P ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)), primeSpectrumIdealNormIdealDef_10 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          SchemesCurvesNs516 v β (f.apply^[i] ![a, 1]) ∧ ∀ s < i, ¬ SchemesCurvesNs516 v β (f.apply^[s] ![a, 1])

def IsAbelianHeightsEqPred220 : Prop :=
  ∀ G G', Lift G G' → PrimeSpectrumCardValStruct → AbelianHeightsStruct14 → IsAbelianHeightsLePred26 G → CombinatoricsGraphNs954 G →
    IsCoprimeExistsPred34 G → IsAbelianHeightsNeZeroPred96 G → IsPolyPrimeSpectrumValExistsPred G'

def IsPolyPrimeSpectrumCoprimeExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F) (i : ℕ)
    (P Q : Polynomial F), 1 ≤ d → IsPolyLePred g f → ht β ≤ g → i ≤ g → P.Monic →
      polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) = P * Q → IsCoprime P Q →
      ∃ S : Finset (HeightOneSpectrum (𝓞 F)), primeSpectrumIdealNormIdealDef_10 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) →
            IsPrimeSpectrumValPrimeSpectrumLePred v β (f.apply^[i] ![a, 1])

def IsAbelianHeightsEqPred668 : Prop :=
  ∀ G G', Lift G G' → PrimeSpectrumCardValStruct → AbelianHeightsStruct14 → IsAbelianHeightsLePred26 G → CombinatoricsGraphNs954 G →
    IsCoprimeExistsPred34 G → IsAbelianHeightsNeZeroPred96 G → IsPolyPrimeSpectrumCoprimeExistsPred G'

def IsPolySeparableNatDegNeZeroPred (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : Polynomial F), g₀ ≤ g → MatrixLinearNs1500 g P → P.Separable → ∀ x : F,
    P.eval x ≠ 0 → ((P.natDegree : ℝ) - 3) * ht x ≤ abelianHeightsDef_528 P x + G g ∧
      ((P.natDegree : ℝ) - 6) * ht x ≤ IsPolyPrimeSpectrumIdealNormLePred P x + G g

def IsAbelianHeightsEqPred162 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegStruct2 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    IsSeparableNatDegNeZeroPred F G g₀ → IsPolySeparableNatDegNeZeroPred F G' g₀

def IsFinrankLePred50 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegAbsStruct → PrimeSpectrumSumStruct2 → PolyNatDegStruct10 → IsFinrankSumNeZeroPred2 G →
    IsPolyPrimeSpectrumValExistsPred G → ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      IsPolySeparableNatDegNeZeroPred F G g → CoreArithmeticFieldNs46 F g (G' g)

def IsFinrankLePred32 : Prop :=
  ∀ G G', Lift G G' → CoeffNatDegAbsStruct → PrimeSpectrumSumStruct2 → CardStruct78 → PolyCoprimeCardStruct →
    IsFinrankSumNeZeroPred2 G → IsPolyPrimeSpectrumValExistsPred G → IsPolyPrimeSpectrumCoprimeExistsPred G →
      ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
        IsPolySeparableNatDegNeZeroPred F G g → CoreArithmeticFieldNs22 F g (G' g)

def IsAbelianHeightsEqPred290 : Prop :=
  ∀ B, AbelianHeightsStruct112 → CoreArithmeticFieldNs24 ℚ B → CoreArithmeticFieldNs36 B

end Corollaries.AbelianHeightsNs156
