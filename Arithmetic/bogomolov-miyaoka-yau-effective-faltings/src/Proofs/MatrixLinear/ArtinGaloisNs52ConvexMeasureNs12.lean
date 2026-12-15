import Proofs.MatrixLinear.ArtinGaloisNs52AbelianHeightsNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal

def ConvexMeasureNs12 : Prop := ∀ m : ℕ, ∃ q : Fin m → ℝ≥0, (∀ i, q i ≠ 0) ∧ ∀ β : Fin m → ℤ, ∏ i, q i ^ β i = 1 → β = 0

def Full : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M)
  (v : Valuation M ℝ≥0), Algebra.IsAlgebraic (adjoin F (range x)) M → ArtinGaloisNs356 F v → (∀ i, x i ≠ 0) →
    (∀ β : Fin m → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) → (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) ∧
      ∀ u, u ≠ 0 → ∃ (e : ℕ) (β : Fin m → ℤ), 0 < e ∧ v u ^ e = ∏ i, v (x i) ^ β i

def CoreArithmeticNs64 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), ArtinGaloisNs356 F v →
  (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) → ∀ (d : ℕ) (f : Fin d → M), LinearIndependent F f →
    ∃ g : Fin d → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧ Function.Injective fun i => v (g i)

def IsClosedSchemeExistsPred : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M),
  AlgClosureLoc10 F x → ∃ X : Finset M, MatrixLinearNs2662 F X ∧ IsMvpolyPolySumExistsPred26 F m X

def IsMatrixLinearExistsPred412 : Prop := ∀ m d α : ℕ, (∀ p₀ : ℕ, ∃ p ≥ p₀, d * p ^ m ≤ α * (p + m).choose m) → m.factorial * d ≤ α

def IsMatrixLinearExistsPred88 : Prop := ∀ (r c : ℕ) (α β θ : ℝ), 0 ≤ α → 0 ≤ β → θ < α - (r + 1) * β → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  θ * (n + c : ℕ) ^ (r + 1) <
    (r + 1).factorial * (α * (n + (r + 1)).choose (r + 1) - (n + c : ℕ) * (β * (n + c + r).choose r))

def MatrixLinearStruct : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  IsLinIndepSubmoduleMatrixExistsPred4 F I → ∀ A B, MatrixLinearNs2662 F A → MatrixLinearNs2662 F B → ∃ c : ℕ, ∀ n : ℕ, ∃ d : ℕ,
    ConvexMeasureNs74 F (PolynomialRingsNs2238 F ((n + c) • (core_arithmetic_eq_lem_154 id A - core_arithmetic_eq_lem_154 id B))) d ∧ I (fun _ => A) * (n + (r + 1)).choose (r + 1) ≤
      d + (n + c) * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)

def CombinatoricsGraphNs838 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  IsLinIndepSubmoduleMatrixExistsPred4 F I → ∀ X A B, MatrixLinearNs2662 F X → IsMvpolyPolySumExistsPred26 F (r + 1) X → MatrixLinearNs2662 F A → MatrixLinearNs2662 F B → ∀ θ : ℝ, 0 ≤ θ →
    θ < I (fun _ => A) - (r + 1) * (I (Fin.cons B fun _ => A) : ℝ) → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      n • (core_arithmetic_eq_lem_154 id A - core_arithmetic_eq_lem_154 id B) ∈ EffectiveForm F ∧ ∃ A', MatrixLinearNs2662 F A' ∧ n • (core_arithmetic_eq_lem_154 id A - core_arithmetic_eq_lem_154 id B) + core_arithmetic_eq_lem_154 id X - core_arithmetic_eq_lem_154 id A' ∈ EffectiveForm F ∧
        ∀ A'', MatrixLinearNs2662 F A'' → core_arithmetic_eq_lem_154 id A'' = core_arithmetic_eq_lem_154 id A' → θ * n ^ (r + 1) ≤ I fun _ => A''

def MatrixLinearStruct128 : Prop := ∀ (G : Type) [AddCommGroup G] (C IsPolynomialRingsExistsPred180 : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C IsPolynomialRingsExistsPred180 I → ProdStruct8 C IsPolynomialRingsExistsPred180 I

def MatrixLinearStruct2 : Prop := ∀ (G : Type) [AddCommGroup G] (C IsPolynomialRingsExistsPred180 : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C IsPolynomialRingsExistsPred180 I → Pair C IsPolynomialRingsExistsPred180 r fun A B => I (Fin.cons B fun _ => A)

def IsMvpolyPolyFinrankExistsPred48 : Prop := ∀ (G : Type) [AddCommGroup G] (C IsPolynomialRingsExistsPred180 : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), CombinatoricsGraphNs232 C IsPolynomialRingsExistsPred180 r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ IsPolynomialRingsExistsPred180 → ∃ ω : ℝ, 0 < ω ∧
    (∀ η > 0, ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ IsPolynomialRingsExistsPred180 ∧ (ω - η) * k ^ (r + 1) ≤ l A A) ∧
      ∀ A ∈ C, ∀ B ∈ C, ∀ k : ℕ, 0 < k → k • (P - N) - (A - B) ∈ IsPolynomialRingsExistsPred180 → l A A - (r + 1) * l A B ≤ ω * k ^ (r + 1)

def ConvexMeasureNs1588 : Prop := ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (G : Type) [AddCommGroup G] (C IsPolynomialRingsExistsPred180 : Set G) (l : G → G → ℝ) (X : G),
  CombinatoricsGraphNs232 C IsPolynomialRingsExistsPred180 r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ IsPolynomialRingsExistsPred180 →
    ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ IsPolynomialRingsExistsPred180 ∧ k * (l A P - l A N) ≤ κ * l A A

def SchemesCurvesNs38 : Prop := ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (G : Type) [AddCommGroup G] (C IsPolynomialRingsExistsPred180 : Set G) (l : G → G → ℝ) (X : G),
  CombinatoricsGraphNs232 C IsPolynomialRingsExistsPred180 r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ IsPolynomialRingsExistsPred180 →
    (∀ A ∈ C, τ * l A H ≤ l A P - l A N) → ∃ n : ℕ, 0 < n ∧ n • (P - N - H) ∈ IsPolynomialRingsExistsPred180

def SchemesCurvesNs42 : Prop := ∀ (G : Type) [AddCommGroup G] (C IsPolynomialRingsExistsPred180 : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), CombinatoricsGraphNs232 C IsPolynomialRingsExistsPred180 r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ ε : ℝ, 0 < ε → (∀ A ∈ C, ε * l A H ≤ l A P - l A N) → ∃ n : ℕ, n • (P - N) - H ∈ IsPolynomialRingsExistsPred180

def CoreArithmeticNs3330 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F] (r : ℕ)
  (x : Fin (r + 1) → M), AlgClosureLoc10 F x → ∃ l X, CombinatoricsGraphNs232 (Cone F (M := M)) (EffectiveForm F) r l X ∧ ∀ φ ∈ Cone F (M := M),
    ∃ (η : Finset M → ℝ) (γ : ℝ), ArtinGaloisStruct470 F η ∧ 0 < γ ∧ ∀ B, MatrixLinearNs2662 F B → l φ (core_arithmetic_eq_lem_154 id B) = γ * η B

def ArtinGaloisDegreeNs : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F],
  (⊤ : IntermediateField F M).FG → ∀ (P N H Z : Finset M) (ε : ℝ), 0 < ε → MatrixLinearNs2662 F H →
    (∀ η, ArtinGaloisStruct470 F η → ε * η H ≤ η P - η N) → ∃ n : ℕ, n • (core_arithmetic_eq_lem_154 id P - core_arithmetic_eq_lem_154 id N) - core_arithmetic_eq_lem_154 id Z ∈ EffectiveForm F

def IsMatrixLinearEqPred1908 : Prop := IsAbelianHeightsNeZeroPred70
def IsMatrixLinearEqPred1454 : Prop := ZetaLSeriesNs
def IsMatrixLinearEqPred404 : Prop := ArtinGaloisNs3152.ArtinGaloisStruct454 → ZetaLSeriesNs → MatrixLinearStruct146
def IsMatrixLinearEqPred550 : Prop := CombinatoricsGraphNs34
def IsMatrixLinearEqPred560 : Prop := CombinatoricsGraphNs12
def IsMatrixLinearEqPred252 : Prop := DegStruct10 → MatrixLinearStruct246
def IsMatrixLinearEqPred226 : Prop := ZetaLSeriesNs → WittSubspaceNs960
def AbelianHeightsNs546 : Prop := WittSubspaceNs960 → CoreArithmeticNs24
def IsMatrixLinearEqPred40 : Prop := CoreArithmeticNs24 → IsMatrixLinearEqPred1712
def IsMatrixLinearEqPred1706 : Prop := MatrixLinearStruct146 → IsMatrixLinearEqPred690
def ArtinGaloisNs1700 : Prop := Lift
def IsMatrixLinearEqPred1214 : Prop := WittSubspaceNs896
def PolynomialRingsNs720 : Prop := WittSubspaceNs896 → ArtinGaloisNs748
def IsMatrixLinearEqPred1418 : Prop := MatrixLinearNs1826
def IsArtinGaloisEqPred1300 : Prop := Lift → MatrixLinearGradingNs
def IsArtinGaloisEqPred1308 : Prop := WittSubspaceNs896 → MatrixLinearNs1826 → MatrixLinearGradingNs → WittSubspaceNs64
def IsArtinGaloisEqPred1876 : Prop := ArtinGaloisNs748 → MatrixLinearNs1826 → WittSubspaceNs64 → Indep
def IsMatrixLinearEqPred930 : Prop := Lift → IsMatrixLinearEqPred
def IsMatrixLinearEqPred1746 : Prop := MatrixLinearNs1024
def IsMatrixLinearEqPred1292 : Prop := IsInjSumExistsPred6
def IsMatrixLinearEqPred272 : Prop := CombinatoricsGraphNs12 → MatrixLinearNs1024 → IsInjSumExistsPred6 → AbelianHeightsNs112
def IsIdealEqPred8 : Prop := ArtinGaloisNs3152.ArtinGaloisStruct454 → IsAbelianHeightsNeZeroPred70 → General
def IsMatrixLinearEqPred44 : Prop := WittSubspaceNs896 → IsMatrixLinearMemPred
def IsMatrixLinearEqPred1628 : Prop := General → IsMatrixLinearMemPred → IsMatrixLinearEqPred1042
def IsMatrixLinearEqPred596 : Prop := DegStruct10 → LinearRecurrenceNs64 → FinrankLogStruct10
def IsMatrixLinearEqPred686 : Prop := FinrankStruct130
def IsMatrixLinearEqPred786 : Prop := MatrixLinearStruct364
def IsArtinGaloisEqPred1516 : Prop := CoreArithmeticEvalNs
def MatrixLinearNs550 : Prop := FinrankStruct130 → MatrixLinearStruct364 → CoreArithmeticEvalNs → WittSubspaceNs16
def IsMatrixLinearEqPred426 : Prop := FinrankLogStruct10 → WittSubspaceNs16 → IsIdealExistsPred32
def IsArtinGaloisEqPred1648 : Prop := Indep → IsMatrixLinearEqPred1042 → IsIdealExistsPred32 → IsMvpolyPolyFinrankExistsPred92
def IsMatrixLinearEqPred700 : Prop := IsMatrixLinearEqPred1712 → IsMatrixLinearEqPred690 → Lift → Indep → IsMatrixLinearEqPred → AbelianHeightsNs112 → IsMvpolyPolyFinrankExistsPred92 → ConvexMeasureNs62
def IsMatrixLinearEqPred414 : Prop := ConvexMeasureNs12
def IsArtinGaloisEqPred1086 : Prop := IsAbelianHeightsNeZeroPred70 → Full
def IsCoreArithmeticEqPred1606 : Prop := IsAbelianHeightsNeZeroPred70 → CoreArithmeticNs64
def IsMatrixLinearEqPred724 : Prop := IsAbelianHeightsNeZeroPred70 → MatrixLinearStruct146 → CombinatoricsGraphNs34 → ConvexMeasureNs12 → Full → CoreArithmeticNs64 → IsClosedSchemeExistsPred
def IsMatrixLinearEqPred340 : Prop := IsMatrixLinearExistsPred412
def IsMatrixLinearEqPred624 : Prop := IsMatrixLinearExistsPred88
def IsMatrixLinearEqPred768 : Prop := MatrixLinearStruct
def IsMatrixLinearEqPred1918 : Prop := CombinatoricsGraphNs34 → IsMatrixLinearExistsPred412 → IsMatrixLinearExistsPred88 → MatrixLinearStruct → CombinatoricsGraphNs838
def IsMatrixLinearEqPred280 : Prop := MatrixLinearStruct128
def IsMatrixLinearEqPred1272 : Prop := MatrixLinearStruct128 → MatrixLinearStruct2
def IsCoreArithmeticEqPred828 : Prop := IsMvpolyPolyFinrankExistsPred48
def IsMatrixLinearEqPred1526 : Prop := IsMvpolyPolyFinrankExistsPred48 → ConvexMeasureNs1588
def IsMatrixLinearEqPred122 : Prop := ConvexMeasureNs1588 → SchemesCurvesNs38
def IsSchemesCurvesEqPred132 : Prop := SchemesCurvesNs38 → SchemesCurvesNs42
def IsMatrixLinearEqPred36 : Prop := CombinatoricsGraphNs34 → CombinatoricsGraphNs12 → MatrixLinearStruct246 → ConvexMeasureNs62 → IsClosedSchemeExistsPred → CombinatoricsGraphNs838 → MatrixLinearStruct2 → CoreArithmeticNs3330
def IsMatrixLinearEqPred90 : Prop := IsAbelianHeightsNeZeroPred70 → CombinatoricsGraphNs34 → CombinatoricsGraphNs12 → MatrixLinearStruct246 → ArtinGaloisNs748 → SchemesCurvesNs42 → CoreArithmeticNs3330 → ArtinGaloisDegreeNs
def IsArtinGaloisEqPred162 : Prop := IsAbelianHeightsNeZeroPred70 → ArtinGaloisDegreeNs → Dual

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
