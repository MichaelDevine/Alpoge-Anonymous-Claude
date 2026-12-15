module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

def Ext.matrix_linear_eq_of_mvpoly_poly_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ)

def IsArtinGaloisLePred106 : Prop := ∀ (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.CombinatoricsGraphNs34 →
  h.ConvexMeasureReductionNs2 (((h.W.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) ∧
    h.height_2 (((h.W.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) ≤ artinGaloisDef_1328 * (norm_integral_eq_of_measurable_lem (h.W.F x) + δ)

def IsLogSumExistsPred2 : Prop := ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k), ∃ IsSumPrimeExistsPred2 : CoreArithmeticNs226 L → ℝ, (∀ p, 0 ≤ IsSumPrimeExistsPred2 p) ∧
  (∀ s : Finset (CoreArithmeticNs226 L), ∑ p ∈ s, IsSumPrimeExistsPred2 p * h.galoisLogCardDef p ≤
    2 * E.PolynomialRingsNs1248 * (∑ v, h.height_2 (E.z v) + artinGaloisDef_1328 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248))) ∧
  ∀ (p : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k), E.ArtinGaloisNs1788 p E' →
    (∀ (q : L × L) (q' : PrimeZmodPrimeStruct p.1.P × PrimeZmodPrimeStruct p.1.P), q ≠ 0 → q' ≠ 0 →
      norm_integral_eq_of_measurable_lem ((E'.h (h.A.res p.1.P).mass).convex_measure_eq_lem_120 q') ^ 2 = norm_integral_eq_of_measurable_lem ((E.h h.W.mass).convex_measure_eq_lem_120 q) ^ 2 + 2 * IsSumPrimeExistsPred2 p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.MatrixLinearNs2764 (p.1.ι q.1, p.1.ι q.2) →
      dist (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))) (E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 p

def IsIdealNormIdealCardExistsPred : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr y j| : ℝ) ≤ artinGaloisDef_1328 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

def IsAbsSumLePred44 : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr a j| : ℝ) ≤ artinGaloisDef_1328 * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ artinGaloisDef_1328 * ∑ j, (|(h.matrix_linear_eq_of_mvpoly_poly_lem τ).repr a j| : ℝ)

def IsGaloisIdealNormIdealExistsPred2 : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ artinGaloisDef_1328 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ artinGaloisDef_1328 * ‖φ π‖

end ConvexMeasureReductionNs

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def artinGaloisDef_154 (p : CoreArithmeticNs226 L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (norm_integral_eq_of_measurable_lem (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z).matrix_linear_eq_lem_3254 ^ 2 -
    tensorLiouvilleDef_126 (h.primeDef_126 p (y ⊞₂ z)).matrix_linear_eq_lem_3254 (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z).matrix_linear_eq_lem_3254) / (4 * R)

def IsLogLePred24 (artinGaloisDef_1328 : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.ConvexMeasureReductionNs2 y → h.ConvexMeasureReductionNs2 z → ConvexMeasureNs1194 y δ R → ConvexMeasureNs1194 z δ R →
    ∀ (ν : h.ConvexMeasureNs) (s : Finset (CoreArithmeticNs226 L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.logSumDef_14 ν (y ⊞₂ z) + ∑ p ∈ s, h.galoisLogCardDef p * h.artinGaloisDef_154 p y z R ≤
        h.logSumDef_14 ν y + h.logSumDef_14 ν z + artinGaloisDef_1328 * R * Real.log (2 * R / δ)

def IsLogCoprimeSumLePred2 (artinGaloisDef_1328 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k),
    (∀ s : 𝓞 L, E.MatrixLinearNs2764 ((s : L), 1) → h.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 ((s : L), 1)) ∧
      h.height_2 (E.convex_measure_eq_lem_120 ((s : L), 1)) ≤ ∑ v, h.height_2 (E.z v) +
        artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.PolynomialRingsNs1248 + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.MatrixLinearNs2764 ((p.1 : L), (p.2 : L)) →
      h.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))) ∧
      h.height_2 (E.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.height_2 (E.z v) +
        artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * (Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) + ht p)

structure ArtinGaloisStruct66 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.ConvexMeasureNs104 (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

def IsLogSumLePred (artinGaloisDef_1328 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k), 1 ≤ k → E.MatrixLinearNs2764 (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.ArtinGaloisStruct66 E s W → ∀ m : ℕ, (∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (m * s v)) →
      h.height_2 (E.convex_measure_eq_lem_120 (0, 1)) ≤ ∑ v, h.height_2 (E.z v) + artinGaloisDef_1328 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        artinGaloisDef_1328 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

def IsLogCardSumLePred2 (artinGaloisDef_1328 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.height_2 (E.convex_measure_eq_lem_120 ((Q : L), 1)) ≤ ∑ v, h.height_2 (E.z v) +
      Real.log Q * (∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (-((v : ℕ) : L), 1)) - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 ((Q : L), 1)) ^ 2) +
      artinGaloisDef_1328 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

def logSumDef (artinGaloisDef_1328 : ℝ) {k : ℕ} (E : h.ArtinGaloisNs1830 k) (Hp : ℕ) : ℝ :=
  artinGaloisDef_1328 * ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * (∑ v, h.height_2 (E.z v) +
    ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) + ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp)

def IsSumExistsPred12 (artinGaloisDef_1328 : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.ConvexMeasureReductionNs2 (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))) ∧
    h.height_2 (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))) ≤ h.logSumDef artinGaloisDef_1328 E Hp ∧
    ∃ err : CoreArithmeticNs226 L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (CoreArithmeticNs226 L), ∑ q ∈ s, err q * h.galoisLogCardDef q ≤ h.logSumDef artinGaloisDef_1328 E Hp) ∧
      ∀ (q : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k), E.ArtinGaloisNs1788 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.primeDef_126 q (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L)))) (E'.matrixLinearDef_38.convex_measure_eq_lem_120 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.PolynomialRingsNs1248 * err q

end ConvexMeasureReductionNs


namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def logSumDef_12 (ν : h.ConvexMeasureNs) : ℝ := ∑ p ∈ ν.supp, h.galoisLogCardDef p * dist (ν.n p) Chain2.o

def IsLogDisjointExistsPred (artinGaloisDef_1328 : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset CombinatoricsGraphNs16), h.IsRat y R B → MatrixLinearNs370.ConvexMeasureConeNs26 I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset CombinatoricsGraphNs16), Disjoint J I₀ ∧ MatrixLinearNs370.ConvexMeasureConeNs26 (I ∪ J) y' ∧
      h.IsRat y' (artinGaloisDef_1328 * R) (B + artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ artinGaloisDef_1328 * norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 y) + δ ∧ norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 y') ≤ δ ∧
      ∀ ν : h.ConvexMeasureNs, h.logSumDef_14 ν y' ≤ h.logSumDef_14 ν y + artinGaloisDef_1328 * R * Real.log (2 * R / δ) + dist y' y * h.logSumDef_12 ν

def IsDisjointExistsPred4 (artinGaloisDef_1328 : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 S₀ → ConvexMeasureNs1194 S₀ δ R → MatrixLinearNs370.ConvexMeasureConeNs26 J S₀ →
    h.height_2 S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ MatrixLinearNs1282 : h.W.M.F, h.ConvexMeasureReductionNs2 MatrixLinearNs1282 ∧ ConvexMeasureNs1194 MatrixLinearNs1282 δ (R + 1) ∧ (∃ J' : Finset CombinatoricsGraphNs16, MatrixLinearNs370.ConvexMeasureConeNs26 J' MatrixLinearNs1282 ∧ Disjoint J' I') ∧
      dist MatrixLinearNs1282 S₀ ≤ κ ∧ h.height_2 MatrixLinearNs1282 ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.ConvexMeasureReductionNs2 x → ConvexMeasureNs1194 x δ R → MatrixLinearNs370.ConvexMeasureConeNs26 I' x → norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 x) ≤ κ / (B + 3) →
        h.height_2 MatrixLinearNs1282 - artinGaloisDef_1328 - artinGaloisDef_1328 * R * Real.log (2 * R / δ) ^ 2 ≤ h.height_2 (MatrixLinearNs1282 ⊞₂ x)

end ConvexMeasureReductionNs

structure CoreArithmeticNs134 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ artinGaloisDef_1328
  convex_measure_le_lem_1108 : (Fintype.card h.D : ℝ) ≤ artinGaloisDef_1328
  val_fld_5288 : 0 < m0
  val_fld_1710 : (m0 : ℝ) ≤ artinGaloisDef_1328
  coreArithmeticDef_2316 : h.IsArtinGaloisLePred106 artinGaloisDef_1328
  box : h.IsLogLePred24 artinGaloisDef_1328
  schemes_curves_eq_lem_2522 : h.IsLogCoprimeSumLePred2 artinGaloisDef_1328
  primePrimeDef_28 : h.IsLogSumLePred artinGaloisDef_1328
  val_fld_1778 : h.IsLogCardSumLePred2 artinGaloisDef_1328
  node : h.IsSumExistsPred12 artinGaloisDef_1328
  val_fld_1874 : h.IsLogDisjointExistsPred artinGaloisDef_1328
  val_fld_2278 : h.IsDisjointExistsPred4 artinGaloisDef_1328
  goodReduction : h.IsLogSumExistsPred2 artinGaloisDef_1328
  cover : h.IsIdealNormIdealCardExistsPred artinGaloisDef_1328
  house : h.IsAbsSumLePred44 artinGaloisDef_1328
  short : h.IsGaloisIdealNormIdealExistsPred2 artinGaloisDef_1328 m0

end AnalyticZeroFree.Field
