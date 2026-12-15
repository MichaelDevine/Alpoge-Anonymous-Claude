module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdeal

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module MvPolynomial AbcStatement

def abelianHeightsDef_592 {K : Type} [Field K] (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

structure CombinatoricsGraphPointsNs (F : Type) [Field F] (d : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous d
  val_fld_5852 : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace CombinatoricsGraphPointsNs

variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d)

def apply (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def abelianHeightsDef_250 (x : Fin 2 → AlgebraicClosure F) : Fin 2 → AlgebraicClosure F :=
  fun e => aeval x (f.form e)

def zmodZmodDef_10 (α : Fin 2 → F) (n : ℕ) : Fin 2 → F := f.apply^[n] α

def IsAbelianHeightsExistsPred256 (α : Fin 2 → F) : Prop :=
  ∃ i j : ℕ, i < j ∧ abelianHeightsDef_592 (f.zmodZmodDef_10 α i) (f.zmodZmodDef_10 α j) = 0

def IsMvpolyPolyAbsExistsPred44 (β : F) : Prop :=
  ∃ γ : Fin 2 → AlgebraicClosure F, γ ≠ 0 ∧
    (f.abelianHeightsDef_250^[2] γ) 0 = algebraMap F _ β * (f.abelianHeightsDef_250^[2] γ) 1 ∧ γ 0 ≠ algebraMap F _ β * γ 1

def mvpolyPolyMvpolyDef_16 (φ : CombinatoricsGraphPointsNs F d) : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (mvpolyPolyMvpolyDef_16 φ i) (φ.form e)

def mvpolyPolyDef_956 (β : F) (i : ℕ) : MvPolynomial (Fin 2) F :=
  f.mvpolyPolyMvpolyDef_16 i 0 - MvPolynomial.C β * f.mvpolyPolyMvpolyDef_16 i 1

def IsDerivExistsPred10 (β : F) (i : ℕ) (γ : Fin 2 → AlgebraicClosure F) : Prop :=
  aeval γ (f.mvpolyPolyDef_956 β i) = 0 ∧ ∃ k, aeval γ (pderiv k (f.mvpolyPolyDef_956 β i)) ≠ 0

def IsPrimeSpectrumAbsExistsPred2 (β : F) : Prop :=
  {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
    ∃ i, f.IsDerivExistsPred10 β i P.rep}.Infinite

variable [NumberField F]

def SchemesCurvesNs516 (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  v.valuation F (x 0 - β * x 1) < v.valuation F (x 1)

def IsPrimeSpectrumValPrimeSpectrumLePred (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  SchemesCurvesNs516 v β x ∧ ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (x 0 / x 1 - β)

def IsPrimeSpectrumNePred (α : Fin 2 → F) (β : F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  SchemesCurvesNs516 v β (f.zmodZmodDef_10 α n) ∧
    ∀ m < n, (f.zmodZmodDef_10 α m) 0 ≠ β * (f.zmodZmodDef_10 α m) 1 → ¬ SchemesCurvesNs516 v β (f.zmodZmodDef_10 α m)

end CombinatoricsGraphPointsNs

def IsAbelianHeightsExistsPred92 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.IsAbelianHeightsExistsPred256 α →
    f.IsMvpolyPolyAbsExistsPred44 β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v, f.IsPrimeSpectrumNePred α β n v

def IsAbelianHeightsExistsPred184 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.IsAbelianHeightsExistsPred256 α →
    f.IsPrimeSpectrumAbsExistsPred2 β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v,
      f.IsPrimeSpectrumNePred α β n v ∧ CombinatoricsGraphPointsNs.IsPrimeSpectrumValPrimeSpectrumLePred v β (f.zmodZmodDef_10 α n)

def IsPolyPrimeNatDegExistsPred : Prop :=
  ∀ (f : Polynomial ℤ) (α : ℤ), 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def AbelianHeightsStruct28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsSeparableExistsPred6 F → IsAbelianHeightsExistsPred92 F

def AbelianHeightsStruct76 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsSeparableExistsPred6 F → IsAbelianHeightsExistsPred184 F

def IsMvpolyPolyEqPred40 : Prop := IsSeparableExistsPred6 ℚ → IsPolyPrimeNatDegExistsPred

namespace CombinatoricsGraphPointsNs

variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d)

def polynomial_rings_eq_of_mvpoly_poly_lem_1040 (G : MvPolynomial (Fin 2) F) : Polynomial F := aeval ![Polynomial.X, 1] G

def mvpoly_poly_finrank_eq_zero_lem (x : Fin 2 → F) : F := x 0 / x 1

def IsCoprimeSeparablePolyNeZeroPred (β : F) (i : ℕ) (g : Polynomial F) : Prop :=
  g.Monic ∧ g.Separable ∧ g ∣ polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) ∧
    (∀ s < i, IsCoprime g (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s))) ∧
    ∀ k : ℕ, (f.apply^[k] ![β, 1]) 1 ≠ 0 → g.eval (mvpoly_poly_finrank_eq_zero_lem (f.apply^[k] ![β, 1])) ≠ 0

variable [NumberField F]

def primeSpectrumLogHeightFinrankDef (x : Fin 2 → F) : ℝ := Height.logHeight x / finrank ℚ F

def IsPolyValPrimeSpectrumLtPred (v : HeightOneSpectrum (𝓞 F)) (x y : Fin 2 → F) : Prop :=
  v.valuation F (abelianHeightsDef_592 x y) <
    max (v.valuation F (x 0)) (v.valuation F (x 1)) *
      max (v.valuation F (y 0)) (v.valuation F (y 1))

def abelianHeightsDef_528 (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsPolyPrimeSpectrumIdealNormLePred (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1 ∧
      ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (g.eval x)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsPrimeSpectrumIdealNormIdealExistsPred16 (α : Fin 2 → F) (β : F) (i : ℕ) (g : Polynomial F) (n : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (mvpoly_poly_finrank_eq_zero_lem (f.zmodZmodDef_10 α (n - i))) ≤ 1 ∧
      v.valuation F (g.eval (mvpoly_poly_finrank_eq_zero_lem (f.zmodZmodDef_10 α (n - i)))) < 1 ∧
      ∃ m < n, (f.zmodZmodDef_10 α m) 0 ≠ β * (f.zmodZmodDef_10 α m) 1 ∧ SchemesCurvesNs516 v β (f.zmodZmodDef_10 α m)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end CombinatoricsGraphPointsNs

open CombinatoricsGraphPointsNs

def MatrixLinearStruct242 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (i : ℕ) (x : Fin 2 → F),
    f.apply^[i] x = fun e => eval x (f.mvpolyPolyMvpolyDef_16 i e)

def AbelianHeightsStruct192 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : Fin 2 → F), x 1 ≠ 0 → ht (mvpoly_poly_finrank_eq_zero_lem x) = primeSpectrumLogHeightFinrankDef x

def AbsStruct82 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d), ∃ C : ℝ,
    ∀ x : Fin 2 → F, x ≠ 0 → |primeSpectrumLogHeightFinrankDef (f.apply x) - d * primeSpectrumLogHeightFinrankDef x| ≤ C

def AbsStruct110 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    {P : Projectivization F (Fin 2 → F) | primeSpectrumLogHeightFinrankDef P.rep ≤ B}.Finite

def AbelianHeightsStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d), 2 ≤ d → ∃ C : ℝ,
    ∀ y : Fin 2 → F, y ≠ 0 → ∀ n : ℕ, primeSpectrumLogHeightFinrankDef (f.apply^[n] y) ≤ (d : ℝ) ^ n * (primeSpectrumLogHeightFinrankDef y + C)

def AbelianHeightsStruct44 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F),
    2 ≤ d → α ≠ 0 → ¬ f.IsAbelianHeightsExistsPred256 α → ∃ c C : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c * (d : ℝ) ^ n ≤ primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α n) ∧ primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α n) ≤ C * (d : ℝ) ^ n

def IsAbelianHeightsEqPred270 : Prop := AbsStruct82 → AbelianHeightsStruct18

def IsAbelianHeightsEqPred186 : Prop := AbsStruct82 → AbsStruct110 → AbelianHeightsStruct44

def GoodReduction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F),
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ x y : Fin 2 → F, x ≠ 0 → y ≠ 0 →
      (IsPolyValPrimeSpectrumLtPred v x y → IsPolyValPrimeSpectrumLtPred v (f.apply x) (f.apply y)) ∧ (SchemesCurvesNs516 v β x ↔ IsPolyValPrimeSpectrumLtPred v x ![β, 1])

def WittSubspaceNs32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F), 2 ≤ d →
    f.IsMvpolyPolyAbsExistsPred44 β → ∀ D : ℕ, ∃ (i : ℕ) (g : Polynomial F),
      D ≤ g.natDegree ∧ f.IsCoprimeSeparablePolyNeZeroPred β i g

def PolyCoprimeNatDegStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (β : F), 2 ≤ d →
    f.IsPrimeSpectrumAbsExistsPred2 β → ∀ D : ℕ, ∃ (i : ℕ) (g h : Polynomial F),
      D ≤ g.natDegree ∧ f.IsCoprimeSeparablePolyNeZeroPred β i g ∧ polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) = g * h ∧ IsCoprime g h

def IsPolySeparableNatDegExistsPred2 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 3) * ht x ≤ abelianHeightsDef_528 g x + C

def IsPolySeparableNatDegExistsPred6 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 6) * ht x ≤ IsPolyPrimeSpectrumIdealNormLePred g x + C

def AbelianHeightsStruct130 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsSeparableExistsPred6 F → IsPolySeparableNatDegExistsPred2 F

def AbelianHeightsStruct224 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsPolySeparableNatDegExistsPred2 F → IsPolySeparableNatDegExistsPred6 F

def PolyStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F) (β : F)
    (i : ℕ) (g : Polynomial F), 2 ≤ d → α ≠ 0 → ¬ f.IsAbelianHeightsExistsPred256 α → f.IsCoprimeSeparablePolyNeZeroPred β i g →
    ∃ C : ℝ, ∀ n ≥ i, f.IsPrimeSpectrumIdealNormIdealExistsPred16 α β i g n ≤ C * (n + 1) * (d : ℝ) ^ ((n : ℝ) / 2)

def IsAbelianHeightsEqPred746 : Prop :=
  MatrixLinearStruct242 → AbelianHeightsStruct192 → AbelianHeightsStruct44 → GoodReduction → WittSubspaceNs32 → PolyStruct12 → AbelianHeightsStruct130 →
    AbelianHeightsStruct28

def IsAbelianHeightsEqPred1054 : Prop :=
  MatrixLinearStruct242 → AbelianHeightsStruct192 → AbelianHeightsStruct44 → PolyCoprimeNatDegStruct → PolyStruct12 → AbelianHeightsStruct130 →
    AbelianHeightsStruct224 → AbelianHeightsStruct76

def IsAbelianHeightsEqPred88 : Prop := IsAbelianHeightsExistsPred92 ℚ → IsPolyPrimeNatDegExistsPred

end Corollaries
