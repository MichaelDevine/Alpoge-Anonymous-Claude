module

public import Proofs.ArtinGalois.FieldMatrixLinearEqPart3
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart18
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ArtinGaloisStruct10 (h : Ext L) where
  φ : h.W.M.F → h.W.M.F
  spec : ∀ I : Finset CombinatoricsGraphNs16, ∃ g : SchemesCurvesNs400 CombinatoricsGraphNs16, ∀ y : h.W.M.F, ConvexMeasureConeNs26 I y → φ y = g • y

structure ConvexMeasureIncNs (h : ConvexMeasureReductionNs L) (c : ArtinGaloisStruct10 h.toExt) (p : CoreArithmeticNs226 L) where
  core_arithmetic_eq_lem_17920 : TensorLiouvilleNs6 L (𝓞 L) h.W.M p.1.P p.1.prime_eventually_lem
  R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct p.1.P)
  res : CoreArithmeticNs2216 core_arithmetic_eq_lem_17920 p.1.ι R
  polynomial_rings_eq_of_mvpoly_poly_lem_238 : core_arithmetic_eq_lem_17920.T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16)
  convex_measure_prop_lem_1384 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    polynomial_rings_eq_of_mvpoly_poly_lem_238.app g (core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 S) = core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 ((h.W.act.hom g).app κ S)
  artin_galois_mem_of_matrix_lem_14 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ core_arithmetic_eq_lem_17920.T.C κ, polynomial_rings_eq_of_mvpoly_poly_lem_238.app g (core_arithmetic_eq_lem_17920.polynomial_rings_le_of_nat_deg_lem t S) = core_arithmetic_eq_lem_17920.polynomial_rings_le_of_nat_deg_lem t (polynomial_rings_eq_of_mvpoly_poly_lem_238.app g S)
  convexMeasureDef_382 : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) R
  convex_measure_eq_zero_lem_36 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    res.red ((h.W.act.hom g).app κ S) = (convexMeasureDef_382.hom g).app κ (res.red S)
  line : ∀ x x' : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 → FilteredRingGrading.ConvexMeasureShiftNs (h.W.F x) (h.W.F x') →
    ∀ n : core_arithmetic_eq_lem_17920.norm_iff_lem.T.toConvexMeasureNs1682.X, core_arithmetic_eq_lem_17920.norm_iff_lem.convex_measure_eq_lem_7024 n = 0 →
      core_arithmetic_eq_lem_17920.norm_iff_lem.b (h.W.F x) n + core_arithmetic_eq_lem_17920.norm_iff_lem.b (h.W.F x') n ≤ 0
  len : ℝ
  artin_galois_le_lem_98 : 0 ≤ len
  off : h.W.M.F → ℝ
  artin_galois_eq_lem_9852 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F), off (g • y) = off y
  abs_le_lem_1626 : ∀ y y' : h.W.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → y'.integrable_integral_eq_of_tendsto_lem = 0 → |off y - off y'| ≤ dist y y' * len
  mvpoly_poly_tot_deg_ne_zero_lem_6 : off 0 = 0
  matrix_linear_prop_lem_2210 : ∀ y : h.W.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → -(norm_integral_eq_of_measurable_lem (absDef_564 y) * len) ≤ off y
  artin_galois_exists_lem_540 : ∀ y : h.W.M.F, off y = off y.matrix_linear_eq_lem_3254
  link : ∀ n' : core_arithmetic_eq_lem_17920.norm_iff_lem.T.toConvexMeasureNs1682.X, core_arithmetic_eq_lem_17920.norm_iff_lem.convex_measure_eq_lem_7024 n' = 0 →
    ∃ n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X, (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0 ∧
      ∀ y : h.W.M.F, (h.norm_iff_lem p).b (c.φ y) n = off y + core_arithmetic_eq_lem_17920.norm_iff_lem.b y n'

namespace ConvexMeasureIncNs
variable {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p)

abbrev norm_iff_lem : Place (h.W.M.Sub Unit) := S.core_arithmetic_eq_lem_17920.norm_iff_lem

abbrev X : Type := S.core_arithmetic_eq_lem_17920.T.X

abbrev convex_measure_eq_lem_7024 (n : S.X) : ℝ := S.norm_iff_lem.convex_measure_eq_lem_7024 n

abbrev b (y : h.W.M.F) (n : S.X) : ℝ := S.norm_iff_lem.b y n

abbrev nu_2 (y : h.W.M.F) : S.X := S.norm_iff_lem.nu_2 y

abbrev zmodZmodDef (y : h.W.M.F) : S.R.F := S.res.primeDef_126 y

abbrev CoreArithmeticNs2796 {Γ : Type} (Z : towerBound → Γ) : S.R.F := S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z)

instance h_step_hyp_47932 : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) S.R.F := S.convexMeasureDef_382.convexMeasureDef_44

instance h_step_hyp_50654 : IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) S.R.F :=
  ⟨fun g => ConvexMeasureNs826.convex_measure_eq_lem_3730 (S.convexMeasureDef_382.hom g) (S.convexMeasureDef_382.matrixLinearDef_900 g Unit)⟩

instance h_step_hyp_29592 : SMulCommClass (SchemesCurvesNs400 CombinatoricsGraphNs16) ℝ≥0 S.R.F :=
  ⟨fun g t x => ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 (S.convexMeasureDef_382.hom g) (S.convexMeasureDef_382.matrixLinearDef_900 g Unit) t x⟩

instance h_step_hyp_39326 : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) S.X := S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convexMeasureDef_44

end ConvexMeasureIncNs

def CoreArithmeticNs1634 (h : Ext L) (A B : Set h.W.M.F) : Prop :=
  ∃ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (I I' : Finset CombinatoricsGraphNs16), Disjoint I I' ∧ (∀ y ∈ A, ConvexMeasureConeNs26 I (g • y)) ∧
    ∀ z ∈ B, ConvexMeasureConeNs26 I' (g • z)

def PolynomialRingsNs1660 (h : Ext L) (ρ o : ℝ) (z : h.W.M.F) : Prop := ∃ z' : h.W.M.F, ConvexMeasureExactNs z' ρ ∧ dist z z' ≤ o

def ConvexMeasurePermNs (h : Ext L) (ρ : ℝ) (z : h.W.M.F) : Prop := z.integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem z ≤ ρ

structure Indep {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p) (𝒢 : Set (h.W.M.F × h.W.M.F))
    (A : ℝ≥0) (ρ γ : ℝ) : Prop where
  size : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ConvexMeasurePermNs h.toExt ρ y ∧ ConvexMeasurePermNs h.toExt ρ u
  sup : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z → CoreArithmeticNs1634 h.toExt {y} {z} →
    ∀ m : S.X, S.convex_measure_eq_lem_7024 m = 0 → dist m Chain2.o ≤ A * ρ → S.b y m + S.b z m - A * γ ≤ S.b (y ⊞₂ z) m
  matrix_linear_eq_zero_lem_1342 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z → CoreArithmeticNs1634 h.toExt {y} {z} →
    ∀ o : ℝ, 0 ≤ o → PolynomialRingsNs1660 h.toExt ρ o z → tensorLiouvilleDef_126 (S.zmodZmodDef y) (S.zmodZmodDef z) ≤ γ + ρ * o
  coreArithmeticDef_1080 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z → ConvexMeasurePermNs h.toExt ρ w →
    CoreArithmeticNs1634 h.toExt {y, u} {z, w} → |S.b y (S.nu_2 (A • (u ⊞₂ w))) - S.b y (S.nu_2 (A • u))| ≤ A * γ
  drop : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z → ConvexMeasurePermNs h.toExt ρ w →
    CoreArithmeticNs1634 h.toExt {u} {z, w} → |S.b z (S.nu_2 (A • (u ⊞₂ w))) - S.b z (S.nu_2 (A • w))| ≤ A * γ
  sub : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z → ConvexMeasurePermNs h.toExt ρ w →
    CoreArithmeticNs1634 h.toExt {y, u} {z, w} →
      S.b (y ⊞₂ z) (S.nu_2 (A • (u ⊞₂ w))) ≤ S.b y (S.nu_2 (A • u)) + S.b z (S.nu_2 (A • (u ⊞₂ w))) + A * γ
  strip : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z → ConvexMeasurePermNs h.toExt ρ w →
    CoreArithmeticNs1634 h.toExt {y} {z, w} → ∀ o : ℝ, 0 ≤ o → PolynomialRingsNs1660 h.toExt ρ o w →
      tensorLiouvilleDef_126 (S.zmodZmodDef (y ⊞₂ z)) (S.zmodZmodDef w) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef z) (S.zmodZmodDef w) + γ + 3 * ρ * o

def AbsVariant (h : Ext L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (o : ℝ) : Set (h.W.M.F × h.W.M.F) :=
  {q | q.1.integrable_integral_eq_of_tendsto_lem = 0 ∧ q.2.integrable_integral_eq_of_tendsto_lem = 0 ∧ ∃ (i : ι) (g : SchemesCurvesNs400 CombinatoricsGraphNs16), dist q.1 (g • (ℓ i).1) ≤ o ∧ dist q.2 (g • (ℓ i).2) ≤ o}

def IsGaloisExistsPred6 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ), CoreArithmeticNs134 h artinGaloisDef_1328 m0 → ∃ cp : ArtinGaloisStruct10 h.toExt,
    ∀ (p : CoreArithmeticNs226 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).1) ≤ o ∧ norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).2) ≤ o) →
      (∀ i, norm_integral_eq_of_measurable_lem (ℓ i).1 ≤ ρ / 2 ∧ norm_integral_eq_of_measurable_lem (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → artinGaloisDef_1328 ≤ Real.exp E →
      ∃ S : ConvexMeasureIncNs h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (AbsVariant h.toExt ℓ o) A ρ (c * artinGaloisDef_1328 * ρ ^ 2 * o)

structure ArtinGaloisNs296 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) where
  supp : Finset (CoreArithmeticNs226 L)
  n : ∀ p : CoreArithmeticNs226 L, (S p).X
  convex_measure_eq_lem_7024 : ∀ p : CoreArithmeticNs226 L, (S p).convex_measure_eq_lem_7024 (n p) = 0

namespace ArtinGaloisNs296
variable {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p}

def CoreArithmeticNs3580 (ν : ArtinGaloisNs296 S) (y : h.W.M.F) : ℝ :=
  h.height_2 y - ∑ p ∈ ν.supp, h.galoisLogCardDef p * ((S p).off y + (S p).b y (ν.n p))

end ArtinGaloisNs296

def CoreArithmeticNs1650 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) (y : h.W.M.F) : ℝ :=
  h.height_2 y - ∑ p ∈ s, h.galoisLogCardDef p * (S p).off y

def matrixLinearDef_20 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) : ℝ :=
  ∑ p ∈ s, h.galoisLogCardDef p * (S p).len

end ArtinDedekindLSeries
