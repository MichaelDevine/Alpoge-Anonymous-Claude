module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_328 {w : Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} (ℛ : ArtinGaloisNs36 w sc c B) (g : CoreArithmeticNs2422) :
    Set (w.W.M.F × w.W.M.F) :=
  {y | ∃ (m q : ℕ) (_ : NeZero q) (a a' : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 w.D q), 1 ≤ m ∧ m ≤ sc.n ∧
    ConvexMeasureNs884.ArtinGaloisNs2186 g m a ∧ ConvexMeasureNs884.ArtinGaloisNs2186 g m a' ∧ ConvexMeasureNs1540 w sc m q ∧ MatrixLinearNs1134 X ∧ y = (ℛ.matrix_linear_exists_lem_470 a q X, ℛ.matrix_linear_exists_lem_470 a' q X)}

structure SchemesCurvesNs564 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  w : Quantitative.CombinatoricsGraphNs232 L
  sc : CoreArithmeticNs3364
  B : ℝ
  matrixDef_284 : ℕ
  ℛ : ArtinGaloisNs36 w sc matrixDef_284 B
  Z : ℝ
  prop_fld_1142 : 100 ≤ Z
  artin_galois_le_lem_1856 : w.artinGaloisDef_1328 ^ 10 ≤ Z
  prop_fld_2272 : Z ≤ sc.n
  log_sqrt_le_fld_2 : Real.log sc.lo ≤ Real.sqrt Z
  log_sqrt_le_fld : Real.log sc.Y ≤ Real.sqrt Z
  p : CoreArithmeticNs226 L
  core_arithmetic_le_lem_6742 : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  MatrixLinearNs718 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (MatrixLinearNs718 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : CoreArithmeticNs2422
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 matrixDef_284 sc g
  prop_fld_2382 : g.β * sc.T ≤ B
  core_arithmetic_ne_lem_180 : (g.K : ℝ) ≤ Z
  exp_le_of_log_lem_10 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  CoreArithmeticNs2718 : ℕ
  prop_fld_1156 : 2 ≤ N₁
  prop_fld_324 : 1 ≤ m₁
  prop_fld_2270 : m₁ ≤ CoreArithmeticNs2718
  prop_fld_1272 : (N₁ : ℝ) * g.η ≤ 1 / 50
  IsConvexMeasureLePred64 : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  matrix_linear_eq_lem_10742 : g.K = N₁ * CoreArithmeticNs2718
  υ : ℕ
  prop_fld_1228 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  prop_fld_170 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  cp : ArtinGaloisStruct10 w.toExt
  S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p
  γ : ℝ
  val_fld_704 : 0 < γ
  indep : Indep S (artinGaloisDef_328 ℛ g) (g.β * Z).toNNReal sc.T γ

namespace SchemesCurvesNs564
variable (E : SchemesCurvesNs564 L)

abbrev P : ℕ := (E.p.1.P : ℕ)

def ConvexMeasureSitesNs2 (c : ℕ) : Prop := c ≤ E.matrixDef_284 ∧ E.Z ^ c ≤ E.sc.T ∧ E.γ ≤ (E.sc.T ^ c)⁻¹

theorem ConvexMeasureSitesNs2.mono {E : SchemesCurvesNs564 L} {c c' : ℕ} (hc : c' ≤ c) (h : E.ConvexMeasureSitesNs2 c) : E.ConvexMeasureSitesNs2 c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  refine ⟨le_trans hc h1, le_trans (pow_le_pow_right₀ IsConvexMeasureExistsPred82 hc) h2, le_trans h3 ?_⟩
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)

def A : ℝ≥0 := (E.g.β * E.Z).toNNReal

def Υ : ℕ := E.P ^ E.υ

instance h_step_hyp_29380 : NeZero E.Υ := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def top : ℕ := E.P ^ ⌈E.Z ^ 5⌉₊

instance val_fld_1974 : NeZero E.top := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def SchemesCurvesNs40 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ q ∧ E.P ^ r * E.Υ ^ 2 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

def tensor_liouville_le_lem_2 (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r) :=
  fun o => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (E.w.artinGaloisDef_1058 1 X o)

abbrev core_arithmetic_le_lem_14 (a : ConvexMeasureNs884 L) (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q) : E.S.R.F := E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a q X)

def ArtinGaloisNs1166 (m r : ℕ) (δ : ℝ) (a : ConvexMeasureNs884 L) : Prop :=
  ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (X : towerBound → convexMeasureDef_696 E.w.D q) (X' : towerBound → convexMeasureDef_696 E.w.D q'),
    E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' → MatrixLinearNs1134 X → MatrixLinearNs1134 X' →
    card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r X o ≠ E.tensor_liouville_le_lem_2 r X' o) ≤ E.sc.τ / 8 → dist (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 a q' X') ≤ δ

def artinGaloisDef_740 (r : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - r)

instance val_fld_6016 (r : ℕ) : NeZero (E.artinGaloisDef_740 r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def artin_galois_prop_of_card_lem_82 (r : ℕ) (X : towerBound → convexMeasureDef_696 E.w.D E.top) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) : towerBound → convexMeasureDef_696 E.w.D E.top :=
  fun o j => (((E.tensor_liouville_le_lem_2 r X o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod E.top)

def mvpoly_poly_deriv_exists_lem_52 {q q' : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (Y : towerBound → convexMeasureDef_696 E.w.D q') : towerBound → convexMeasureDef_696 E.w.D q :=
  fun ω j => X ω j + (((Y ω j).val : ℕ) : ZMod q)

def zmodDef_134 (r : ℕ) {q q'' : ℕ} (Y : towerBound → convexMeasureDef_696 E.w.D q) (H : towerBound → convexMeasureDef_696 E.w.D q'') (N : ℕ) : towerBound → convexMeasureDef_696 E.w.D N :=
  fun ω j => (((E.tensor_liouville_le_lem_2 r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N)

def IsArtinGaloisLePred38 (m r : ℕ) (δ : ℝ) (a : ConvexMeasureNs884 L) : Prop :=
  E.SchemesCurvesNs40 m r E.top → ∀ (X : towerBound → convexMeasureDef_696 E.w.D E.top) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
    MatrixLinearNs1134 (fun o => (X o, H o)) → dist (E.core_arithmetic_le_lem_14 a E.top X) (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r X H)) ≤ δ

def card_le_lem_4 (j : ℕ) : Finset ℕ := Finset.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1)

def artinGaloisDef_566 (j : ℕ) : Set ℝ := ⋃ t ∈ E.card_le_lem_4 j, E.g.absDef_114 t

def expDef_24 (j : ℕ) : ℝ := E.g.β * Real.exp (j * E.N₁ * E.g.η)

def artinGaloisDef_610 : ℝ := ((E.N₁ : ℝ) - 1) * E.g.η

def IsLogExpLePred8 (x : (L ≃ₐ[ℚ] L) × ℕ) : (L ≃ₐ[ℚ] L) × ℕ :=
  (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁)

abbrev ArtinGaloisNs950 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ

def IsSubmoduleIffPred (f : ArtinGaloisNs950 L) : ConvexMeasureNs884 L := fun τ k μ =>
  ∑ j ∈ Finset.range E.CoreArithmeticNs2718, if k < f τ j then (E.artinGaloisDef_566 j).indicator 1 μ else 0

abbrev ConvexMeasureNs1294 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℝ≥0

def convex_measure_ne_zero_lem_166 (v : ConvexMeasureNs1294 L) : ConvexMeasureNs884 L := fun τ k μ =>
  ∑ j ∈ Finset.range E.CoreArithmeticNs2718, v τ j k * (E.artinGaloisDef_566 j).indicator 1 μ

open Classical in
def CoreArithmeticNs114 (m r : ℕ) (F : ℕ → ArtinGaloisNs950 L) : Prop :=
  F 0 = 0 ∧ (∀ i < r, ∃ τ j, j < E.CoreArithmeticNs2718 ∧
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j (F i τ j + 1))) ∧
    ∀ i ≤ r, ∀ τ j, F i τ j ≤ m

def Chain2 (m r : ℕ) (f : ArtinGaloisNs950 L) : Prop := ∃ F : ℕ → ArtinGaloisNs950 L, E.CoreArithmeticNs114 m r F ∧ F r = f

def matrix_linear_eq_lem_60 (f : ArtinGaloisNs950 L) : ℕ := ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, f τ j

def IsArtinGaloisNeZeroPred16 (f f' : ArtinGaloisNs950 L) : Prop :=
  ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.CoreArithmeticNs2718 → y.2 < E.CoreArithmeticNs2718 → f x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 → E.IsLogExpLePred8 x ≠ E.IsLogExpLePred8 y

open Classical in
def IsSumProdNeZeroPred : Finset ((L ≃ₐ[ℚ] L) × ℕ) := (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).image E.IsLogExpLePred8

open Classical in
def sumDef_312 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ :=
  ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = V), f x.1 x.2

open Classical in
def matrixDef_392 (v : ConvexMeasureNs1294 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ConvexMeasureNs1294 L :=
  fun τ j k => if E.IsLogExpLePred8 (τ, j) = V then v τ j k else 0

def IsMatrixNePred2 (μ : Type) [DecidableEq μ] : Matrix (Option μ) (Option μ) ℤ :=
  fun i j => if i = j ∨ (i ≠ none ∧ j = none) then 1 else 0

def matrixDef_884 {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ} (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) :
    ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ r) :=
  fun i ω => ∑ j, G i j • E.tensor_liouville_le_lem_2 r (X j) ω

def ArtinGaloisNs1154 (m : ℕ) (a : ConvexMeasureNs884 L) (q : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ E.sc.n ∧ (m : ℝ) ≤ E.Z ∧ ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a ∧ ConvexMeasureNs1540 E.w E.sc m q

def CoreArithmeticNs236 (z : E.w.W.M.F) : Prop := ConvexMeasurePermNs E.w.toExt E.sc.T z ∧ PolynomialRingsNs1660 E.w.toExt E.sc.T (E.sc.T ^ 2)⁻¹ z

def IsArtinGaloisPropPred54 {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) : Prop :=
  MatrixLinearNs1134 (fun o i => X i o)

def artinGaloisDef_332 {ν : Type} [Fintype ν] (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)

def artinGaloisDef_130 {ι : Type} [Fintype ι] (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) : ℝ :=
  tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X))

end SchemesCurvesNs564

end ArtinDedekindLSeries
