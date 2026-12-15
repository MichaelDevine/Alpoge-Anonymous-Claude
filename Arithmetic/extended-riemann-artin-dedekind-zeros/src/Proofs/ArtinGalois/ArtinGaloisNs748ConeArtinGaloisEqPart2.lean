module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmeticEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ConvexMeasure.FieldIntegrableLe2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

namespace ArtinGaloisConeNs

section Cone

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem artin_galois_eq_lem_8438 (x : X) : norm_integral_eq_of_measurable_lem x = dist 0 x := by
  have e := convex_measure_le_lem_3588 (0 : X) x
  rw [convex_measure_eq_lem_2438] at e
  exact e.symm

theorem combinatorics_graph_le_lem_1850 (x y : X) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  rw [artin_galois_eq_lem_8438, artin_galois_eq_lem_8438]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem convex_measure_le_lem_1508 (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have e := convex_measure_eq_lem_7224 x y 0 0
  rw [convex_measure_eq_lem_2438, dist_comm (x ⊞₂ y), ← artin_galois_eq_lem_8438, dist_comm x, dist_comm y, ← artin_galois_eq_lem_8438,
    ← artin_galois_eq_lem_8438] at e
  exact e

end Cone

section h_step_hyp_53812

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X] (S : CoreArithmeticNs3676 𝔏 X)

theorem abs_le_lem_1784 {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y)
    (hy' : IsCardLePred12 y') : |S.wittSubspaceDef_534 n y m - S.wittSubspaceDef_534 n y' m| ≤ dist y y' * dist m n := by
  have e := S.core_arithmetic_le_lem_1526 m hm n hn y y' hy hy'
  have h1 : S.wittSubspaceDef_534 n y m - S.wittSubspaceDef_534 n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold CoreArithmeticNs3676.wittSubspaceDef_534; ring
  rw [h1]
  exact e

theorem abs_le_lem_1288 {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) :
    |S.wittSubspaceDef_534 n y m - S.wittSubspaceDef_534 n y m'| ≤ norm_integral_eq_of_measurable_lem y * dist m m' := by
  have e := S.core_arithmetic_le_lem_1526 m hm m' hm' y 0 hy FilteredRingGrading.convex_measure_eq_zero_lem_854
  rw [S.mvpoly_poly_eq_lem_1076 m hm, S.mvpoly_poly_eq_lem_1076 m' hm'] at e
  have h1 : S.wittSubspaceDef_534 n y m - S.wittSubspaceDef_534 n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold CoreArithmeticNs3676.wittSubspaceDef_534; ring
  rw [h1, artin_galois_eq_lem_8438, dist_comm 0 y]
  exact e

end h_step_hyp_53812

section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem artin_galois_eq_lem_1984 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact h.W.convex_measure_eq_lem_4974 g x y

theorem artin_galois_eq_lem_5992 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : (g • x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact h.W.convex_measure_eq_lem_6816 g x

theorem artin_galois_eq_zero_lem_874 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.convex_measure_eq_lem_2734 g).dist_eq x y

theorem artin_galois_eq_zero_lem_878 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : g • (0 : h.W.M.F) = 0 := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact h.W.convex_measure_eq_zero_lem_490 g

theorem convex_measure_mem_lem_478 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  rw [artin_galois_eq_lem_8438, artin_galois_eq_lem_8438]
  conv_lhs => rw [← artin_galois_eq_zero_lem_878 g]
  exact artin_galois_eq_zero_lem_874 g 0 x

theorem artin_galois_eq_lem_4188 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : h.W.M.F} {R : ℝ} (hy : ConvexMeasureExactNs y R) : ConvexMeasureExactNs (g • y) R :=
  ⟨by rw [ConvexMeasureNs210.convex_measure_eq_lem_14, h.W.convex_measure_eq_lem_2926, hy.1]; simp,
    fun a ha => by rw [ConvexMeasureNs210.convex_measure_eq_lem_14, h.W.convex_measure_eq_lem_2926, hy.2 a ha]; simp⟩

theorem artin_galois_prop_lem_2908 {K : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hx : ConvexMeasureConeNs26 K x) (c : ℝ≥0) :
    ConvexMeasureConeNs26 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, e]

theorem artin_galois_eq_lem_5662 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : g • x.matrix_linear_eq_lem_3254 = (g • x).matrix_linear_eq_lem_3254 := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [h.W.convex_measure_eq_lem_1200, h.W.convex_measure_eq_lem_6816]

theorem artin_galois_eq_lem_4168 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (S : h.W.M.Sub Unit) :
    g • FilteredRingGrading.propIndicator S = FilteredRingGrading.propIndicator ((h.W.act.hom g).app Unit S) := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact convex_measure_eq_lem_5996 (h.W.act.hom g) (h.W.prop_fld_1460 g Unit) S

theorem artin_galois_eq_lem_8418 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) (a : ℝ) :
    g • (FilteredRingGrading.propIndicator (x.step a)).matrix_linear_eq_lem_3254 = (FilteredRingGrading.propIndicator ((g • x).step a)).matrix_linear_eq_lem_3254 := by
  rw [artin_galois_eq_lem_5662, artin_galois_eq_lem_4168, ConvexMeasureNs210.convex_measure_eq_lem_14 _ g x, h.W.convex_measure_eq_lem_2926]

theorem artin_galois_prop_lem_114 {J : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hx : ConvexMeasureConeNs26 J x) (a : ℝ) :
    ConvexMeasureConeNs26 J (FilteredRingGrading.propIndicator (x.step a)).matrix_linear_eq_lem_3254 := by
  intro g I' hg hd
  rw [artin_galois_eq_lem_8418, hx g I' hg hd]

theorem artin_galois_le_lem_3024 (S : h.W.M.Sub Unit) : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S).matrix_linear_eq_lem_3254 ≤ 1 / 2 := by
  have hm : mass_2 (h.W.M.Sub Unit) = 1 := h.W.mass
  have e1 := FilteredRingGrading.convex_measure_eq_lem_4926 hm (FilteredRingGrading.propIndicator S)
  have e2 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) ^ 2 = (FilteredRingGrading.propIndicator S).integrable_integral_eq_of_tendsto_lem := by rw [FilteredRingGrading.integral_eq_lem_300, FilteredRingGrading.convex_measure_eq_lem_3758]
  have h0 := convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator S).matrix_linear_eq_lem_3254
  nlinarith [sq_nonneg ((FilteredRingGrading.propIndicator S).integrable_integral_eq_of_tendsto_lem - 1 / 2)]

theorem core_arithmetic_prop_lem_2340 : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset CombinatoricsGraphNs16, ConvexMeasureConeNs26 I z) →
    ∃ J : Finset CombinatoricsGraphNs16, ∀ z ∈ l, ConvexMeasureConeNs26 J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := core_arithmetic_prop_lem_2340 l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (matrix_eq_zero_lem_168 z hz).mono Finset.subset_union_right

theorem artin_galois_eq_lem_638 (x y : h.W.M.F) : (injDef_80 h).φ (x ⊞₂ y) = (injDef_80 h).φ x ⊞₂ (injDef_80 h).φ y :=
  ConvexMeasureNs826.convex_measure_eq_lem_1150 (computable_eq_lem_48 (artin_galois_eq_lem_2234 h)) (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h) Unit A) x y

theorem artin_galois_eq_zero_lem_92 (x y : h.W.M.F) : dist ((injDef_80 h).φ x) ((injDef_80 h).φ y) = dist x y :=
  (ConvexMeasureNs826.convex_measure_eq_lem_3730 (computable_eq_lem_48 (artin_galois_eq_lem_2234 h)) (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h) Unit A)).dist_eq x y

theorem convex_measure_eq_lem_2200 : (injDef_80 h).φ 0 = 0 :=
  ConvexMeasureNs826.convex_measure_eq_zero_lem_734 (computable_eq_lem_48 (artin_galois_eq_lem_2234 h)) (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h) Unit A)

theorem artin_galois_eq_lem_9690 (x : h.W.M.F) : ((injDef_80 h).φ x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  have e := ConvexMeasureNs826.convex_measure_eq_lem_1608 (computable_eq_lem_48 (artin_galois_eq_lem_2234 h)) (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h) Unit A) x
  unfold FilteredRingGrading.integrable_integral_eq_of_tendsto_lem
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem artin_galois_eq_lem_3232 (x : h.W.M.F) : norm_integral_eq_of_measurable_lem ((injDef_80 h).φ x) = norm_integral_eq_of_measurable_lem x := by
  rw [artin_galois_eq_lem_8438, artin_galois_eq_lem_8438]
  conv_lhs => rw [← convex_measure_eq_lem_2200 (h := h)]
  exact artin_galois_eq_zero_lem_92 0 x

end Ext

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L}

def IsAbsEqPred26 (h : ConvexMeasureReductionNs L) : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) h.W.M := ⟨h.W.act, h.W.prop_fld_1460⟩

theorem artin_galois_eq_lem_3372 {Λ : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X} (σ : SchemesCurvesNs400 CombinatoricsGraphNs16) (hσ : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ Λ = Λ)
    (Y X : h.W.M.F) :
    (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 Λ (σ • Y) ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R Λ (σ • X)) =
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 Λ Y ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R Λ X) := by
  have hR : (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R Λ (σ • X) =
      (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R Λ X) := by
    show convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) Λ (σ • X) = (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) Λ X)
    rw [core_arithmetic_eq_lem_19570 (h.core_arithmetic_eq_lem_17920 p) (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p) (IsAbsEqPred26 h) (h.convex_measure_prop_lem_1384 p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).b (σ • Y) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ n) =
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).b Y n := fun n => ConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 h p σ Y n
  have h_eq_hyp_6316 : (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).b (σ • Y) Λ = (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold CoreArithmeticNs3676.wittSubspaceDef_534
  rw [hR, hb, h_eq_hyp_6316]

theorem artin_galois_eq_lem_6814 (s : MatrixLinearStateNs h p) (Y X : h.W.M.F) :
    s.prodDef_4.b Y (s.prodDef_4.nu_2 X) = (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ Y)
      ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ X)) := by
  have core_arithmetic_eq_lem_15176 : s.prodDef_4.convex_measure_eq_lem_7024 (s.prodDef_4.nu_2 X) = 0 := by
    show s.prodDef_4.norm_iff_lem.convex_measure_eq_lem_7024 (s.prodDef_4.norm_iff_lem.val_fld_6074 X.matrix_linear_eq_lem_3254) = 0
    have hm : mass_2 (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [Place.convex_measure_eq_lem_324, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm]
  rw [s.artin_galois_eq_lem_8352 Y core_arithmetic_eq_lem_15176, s.artin_galois_eq_lem_2824 X]
  rfl

theorem artin_galois_eq_lem_4540 (s : MatrixLinearStateNs h p) (X : h.W.M.F) : s.prodDef_4.nu_2 X = s.prodDef_4.nu_2 X.matrix_linear_eq_lem_3254 := by
  have hm : mass_2 (h.W.M.Sub Unit) = 1 := h.W.mass
  show s.prodDef_4.norm_iff_lem.val_fld_6074 X.matrix_linear_eq_lem_3254 = s.prodDef_4.norm_iff_lem.val_fld_6074 X.matrix_linear_eq_lem_3254.matrix_linear_eq_lem_3254
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm]

end Block

end ArtinGaloisConeNs

namespace ArtinGaloisConeNs2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem matrix_linear_eq_lem_192 (U : ConvexMeasureNs30 h p ℓ A ρ o) (hρ : 1 ≤ ρ) {c : ℝ}
    (hc : (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 9 * U.θ * (ρ + U.θ + 1) ≤ c) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ∀ z v : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z →
      CoreArithmeticNs1634 h.toExt {y} {z, v} → ∀ a : ℝ,
        U.s.prodDef_4.b (y ⊞₂ z) (U.s.prodDef_4.nu_2 (FilteredRingGrading.propIndicator (v.step a))) ≤
          U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (FilteredRingGrading.propIndicator (v.step a))) + c := by
  intro y u h_step_hyp_306 z v hz hap a
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_step_hyp_306
  obtain ⟨k, I, J, matrix_eq_zero_lem_168, -, hA, hB⟩ := disjoint_exists_lem_62 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_mvpoly_poly_hyp_4, -⟩ := hA y (by simp)
  have h_step_hyp_56120 : ConvexMeasureConeNs26 J (k • z) := hB z (by simp)
  have hkv : ConvexMeasureConeNs26 J (k • v) := hB v (by simp)
  have hm : mass_2 (h.W.M.Sub Unit) = 1 := h.W.mass
  have h_lt_hyp_894 : 0 ≤ ρ := by linarith
  have h_ne_zero_hyp_2022 : 0 ≤ U.θ := U.val_fld_6056.le
  have h_eq_hyp_9790 : ∀ Y X : h.W.M.F,
      U.s.prodDef_4.b (k • Y) (U.s.prodDef_4.nu_2 (k • X)) = U.s.prodDef_4.b Y (U.s.prodDef_4.nu_2 X) := fun Y X => by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_2948, ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_3396]
  rw [ArtinGaloisConeNs.artin_galois_eq_lem_4540 U.s (FilteredRingGrading.propIndicator (v.step a)), ← h_eq_hyp_9790 (y ⊞₂ z), ← h_eq_hyp_9790 z,
    ArtinGaloisConeNs.artin_galois_eq_lem_1984, ArtinGaloisConeNs.artin_galois_eq_lem_8418, ArtinGaloisConeNs.artin_galois_eq_lem_6814,
    ArtinGaloisConeNs.artin_galois_eq_lem_6814, ArtinGaloisConeNs.artin_galois_eq_lem_638]
  have matrix_linear_eq_lem_13028 : (k • z).integrable_integral_eq_of_tendsto_lem = 0 := by rw [ArtinGaloisConeNs.artin_galois_eq_lem_5992]; exact hz.1
  have ideal_mem_lem_64 : ConvexMeasureConeNs26 J (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254 := ArtinGaloisConeNs.artin_galois_prop_lem_114 hkv a
  have coreArithmeticDef_1054 : (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254.integrable_integral_eq_of_tendsto_lem = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_532 hm _
  have h_norm_hyp_138 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254 ≤ 1 / 2 := ArtinGaloisConeNs.artin_galois_le_lem_3024 _
  obtain ⟨z₂, h_step_hyp_44324, h_step_hyp_52006, h_step_hyp_13794, h_step_hyp_36270⟩ := convex_measure_exists_lem_492 h.toExt matrix_linear_eq_lem_13028 h_step_hyp_56120 U.val_fld_6056
  obtain ⟨w₂, h_step_hyp_26480, h_step_hyp_22358, h_step_hyp_28808, h_step_hyp_6308⟩ := convex_measure_exists_lem_492 h.toExt coreArithmeticDef_1054 ideal_mem_lem_64 U.val_fld_6056
  obtain ⟨J₀, hJ₀⟩ := ArtinGaloisConeNs.core_arithmetic_prop_lem_2340 U.s.IsSchemesCurvesNeZeroPred10
    (fun z hz => (U.s.log_eventually_lem_8 z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, h_step_hyp_50652, h_step_hyp_42960, val_fld_1388, h_norm_le_hyp_172, -, h_le_hyp_6006⟩ := artin_galois_prop_of_disjoint_lem_10 U.s J₀ hJ₀ matrix_eq_zero_lem_168.symm
  obtain ⟨convexMeasureDef_456, h_step_hyp_36114⟩ := (injDef_80 h.toExt).spec J
  have log_eventually_lem_8 : ∀ x : h.W.M.F, ConvexMeasureConeNs26 J x → IsCardLePred12 x → IsCoreArithmeticExistsPred342 x → norm_integral_eq_of_measurable_lem x ≤ ρ + U.θ →
      IsCardLePred12 (σ • (injDef_80 h.toExt).φ x) ∧ IsCoreArithmeticExistsPred342 (σ • (injDef_80 h.toExt).φ x) ∧
        norm_integral_eq_of_measurable_lem (σ • (injDef_80 h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (injDef_80 h.toExt).φ x) ∈ IsAbsExistsPred58 h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have artinGaloisDef_132 : IsCardLePred12 (σ • (injDef_80 h.toExt).φ x) := by
      show (σ • (injDef_80 h.toExt).φ x).integrable_integral_eq_of_tendsto_lem = 0
      rw [ArtinGaloisConeNs.artin_galois_eq_lem_5992, ArtinGaloisConeNs.artin_galois_eq_lem_9690]
      exact hxc
    have artin_galois_eq_lem_2998 : ConvexMeasureExactNs (σ • (injDef_80 h.toExt).φ x) a := by
      refine ArtinGaloisConeNs.artin_galois_eq_lem_4188 σ ?_
      rw [h_step_hyp_36114 x hxJ]
      exact ArtinGaloisConeNs.artin_galois_eq_lem_4188 convexMeasureDef_456 ha
    have IsCombinatoricsGraphLePred60 : norm_integral_eq_of_measurable_lem (σ • (injDef_80 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [ArtinGaloisConeNs.convex_measure_mem_lem_478, ArtinGaloisConeNs.artin_galois_eq_lem_3232]
      exact hxn
    refine ⟨artinGaloisDef_132, ⟨a, artin_galois_eq_lem_2998⟩, IsCombinatoricsGraphLePred60, fun c hc => ⟨CoreArithmeticNs3676.core_arithmetic_le_lem_5044 artinGaloisDef_132 c, ⟨c * a, artin_galois_eq_lem_2998.smul c⟩, ?_, val_fld_1388,
      h_norm_le_hyp_172, ArtinGaloisConeNs.artin_galois_prop_lem_2908 (h_le_hyp_6006 x hxJ) c⟩⟩
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact (mul_le_mul_of_nonneg_left IsCombinatoricsGraphLePred60 c.2).trans hc
  have h_le_hyp_1312 : norm_integral_eq_of_measurable_lem z₂ ≤ ρ + U.θ := by
    linarith [ArtinGaloisConeNs.combinatorics_graph_le_lem_1850 z₂ (k • z), ArtinGaloisConeNs.convex_measure_mem_lem_478 k z, hz.2,
      dist_comm z₂ (k • z)]
  have h_le_hyp_2106 : norm_integral_eq_of_measurable_lem w₂ ≤ ρ + U.θ := by
    linarith [ArtinGaloisConeNs.combinatorics_graph_le_lem_1850 w₂ (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254,
      dist_comm w₂ (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254]
  obtain ⟨h_step_hyp_26626, h_step_hyp_36040, h_step_hyp_19282, h_step_hyp_3240⟩ := log_eventually_lem_8 z₂ h_step_hyp_13794 h_step_hyp_44324 h_step_hyp_52006 h_le_hyp_1312
  obtain ⟨h_step_hyp_30508, -, h_step_hyp_48072, h_step_hyp_12782⟩ := log_eventually_lem_8 w₂ h_step_hyp_28808 h_step_hyp_26480 h_step_hyp_22358 h_le_hyp_2106
  have matrix_linear_le_lem_796 : ((1 : ℝ≥0) : ℝ) * (ρ + U.θ) ≤ U.r' := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast U.ideal_prime_card_le_lem_2
    rw [NNReal.coe_one, one_mul]
    nlinarith [U.core_arithmetic_le_lem_2526]
  have hp : ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1, (1 : ℝ≥0) • (0 : h.W.M.F)) ∈ U.CoreArithmeticInjNs2 := by
    rw [one_smul]; exact (U.mem i).2.2.2
  have hst := CoreArithmeticNs3676.CoreArithmeticNs50.core_arithmetic_prop_lem_12 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) U.s.artin_galois_mem_lem_414 U.schemes_curves_eq_lem_248 U.IsCoreArithmeticMemPred22 U.adm
    (ρ := ρ + U.θ) hp FilteredRingGrading.convex_measure_eq_zero_lem_854 h_step_hyp_26626 h_step_hyp_36040 h_step_hyp_19282 h_step_hyp_30508 h_step_hyp_48072 (h_step_hyp_12782 1 matrix_linear_le_lem_796) U.convex_measure_le_lem_750
    (h_step_hyp_3240 U.t U.matrix_linear_le_lem_810) U.tot_deg_le_lem_36 U.prop_fld_2326
  have h_step_hyp_14068 : (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 ((1 : ℝ≥0) • (0 : h.W.M.F)) = U.s.IsConvexMeasureExistsPred2 := by
    rw [one_smul]; exact (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).abs_iff_lem_184 _ U.s.artin_galois_mem_lem_414
  have hg0 : (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) U.s.IsConvexMeasureExistsPred2 = 0 := by
    unfold CoreArithmeticNs3676.wittSubspaceDef_534; ring
  rw [h_step_hyp_14068, hg0, one_smul, convex_measure_eq_lem_2438, NNReal.coe_one, one_mul] at hst
  have h_step_hyp_40848 : σ • (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 = (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 :=
    h_step_hyp_42960 _ (U.abs_eq_zero_fld i).1
  have e1 : (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 ⊞₂ σ • (injDef_80 h.toExt).φ z₂ =
      σ • ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1 ⊞₂ (injDef_80 h.toExt).φ z₂) := by
    rw [ArtinGaloisConeNs.artin_galois_eq_lem_1984, h_step_hyp_40848]
  rw [e1, ArtinGaloisConeNs.artin_galois_eq_lem_3372 σ h_step_hyp_50652, ArtinGaloisConeNs.artin_galois_eq_lem_3372 σ h_step_hyp_50652] at hst

  have h_mem_hyp_3806 : U.s.IsConvexMeasureExistsPred2 ∈ (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).Z := (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).val_fld_1920 U.s.artin_galois_mem_lem_414
  have h_step_hyp_47640 : ∀ {x x' : h.W.M.F}, IsCardLePred12 x → IsCardLePred12 x' → IsCardLePred12 (x ⊞₂ x') := fun hx hx' => by
    unfold IsCardLePred12 at *
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hx', add_zero]
  have val_fld_1126 : ∀ {x : h.W.M.F}, x.integrable_integral_eq_of_tendsto_lem = 0 → IsCardLePred12 ((injDef_80 h.toExt).φ x) := fun hx => by
    show ((injDef_80 h.toExt).φ _).integrable_integral_eq_of_tendsto_lem = 0
    rw [ArtinGaloisConeNs.artin_galois_eq_lem_9690]; exact hx
  have h_step_hyp_51108 : IsCardLePred12 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) := (U.IsCoreArithmeticMemPred22.1 _ (U.mem i).1).1
  have h_step_hyp_55076 : IsCardLePred12 ((injDef_80 h.toExt).φ (k • y)) := val_fld_1126 (by rw [ArtinGaloisConeNs.artin_galois_eq_lem_5992]; exact hy0)
  have h_step_hyp_38198 : IsCardLePred12 ((injDef_80 h.toExt).φ (k • z)) := val_fld_1126 matrix_linear_eq_lem_13028
  have h_step_hyp_55258 : IsCardLePred12 ((injDef_80 h.toExt).φ z₂) := val_fld_1126 h_step_hyp_44324
  have h_step_hyp_58166 : IsCardLePred12 ((injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254) := val_fld_1126 coreArithmeticDef_1054
  have h_step_hyp_43770 : IsCardLePred12 ((injDef_80 h.toExt).φ w₂) := val_fld_1126 h_step_hyp_26480
  have hM := (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).prop_fld_256 _ U.s.artin_galois_mem_lem_414 _ h_step_hyp_58166
  have hM₂ := (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).prop_fld_256 _ U.s.artin_galois_mem_lem_414 _ h_step_hyp_43770
  have convexMeasureDef_96 : dist ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2
      ((injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254)) U.s.IsConvexMeasureExistsPred2 ≤ 1 / 2 := by
    rw [(TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).prop_fld_974 _ U.s.artin_galois_mem_lem_414 _ h_step_hyp_58166, ArtinGaloisConeNs.artin_galois_eq_lem_3232]
    exact h_norm_hyp_138
  have h_step_hyp_16816 : dist ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ w₂)) U.s.IsConvexMeasureExistsPred2 ≤
      1 / 2 + U.θ := by
    rw [(TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).prop_fld_974 _ U.s.artin_galois_mem_lem_414 _ h_step_hyp_43770, ArtinGaloisConeNs.artin_galois_eq_lem_3232]
    linarith [ArtinGaloisConeNs.combinatorics_graph_le_lem_1850 w₂ (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254,
      dist_comm w₂ (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254]
  have h_step_hyp_2270 : dist ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2
      ((injDef_80 h.toExt).φ (FilteredRingGrading.propIndicator ((k • v).step a)).matrix_linear_eq_lem_3254))
      ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ w₂)) ≤ U.θ :=
    ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).prop_fld_1100 _ U.s.artin_galois_mem_lem_414 _ _ h_step_hyp_58166 h_step_hyp_43770).trans
      (by rw [ArtinGaloisConeNs.artin_galois_eq_zero_lem_92]; exact h_step_hyp_6308)
  have detDef_12 : dist ((injDef_80 h.toExt).φ (k • y)) ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) ≤ U.θ := by
    rw [ArtinGaloisConeNs.artin_galois_eq_zero_lem_92, h_mvpoly_poly_hyp_4, ← ArtinGaloisConeNs.artin_galois_eq_zero_lem_874 g, smul_inv_smul]
    have h1 : dist y (g • (ℓ i).1) ≤ o := hyg
    have h3 : dist (g • (ℓ i).1) (g • (U.val_fld_2370 i).1) = dist (U.val_fld_2370 i).1 (ℓ i).1 := by
      rw [ArtinGaloisConeNs.artin_galois_eq_zero_lem_874, dist_comm]
    linarith [dist_triangle y (g • (ℓ i).1) (g • (U.val_fld_2370 i).1), (U.sum_ne_zero_of_abs_lem i).1]
  have derivDef_74 : dist ((injDef_80 h.toExt).φ (k • z)) ((injDef_80 h.toExt).φ z₂) ≤ U.θ :=
    (ArtinGaloisConeNs.artin_galois_eq_zero_lem_92 _ _).trans_le h_step_hyp_36270
  have h_step_hyp_48366 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) ≤ ρ := by
    rw [ArtinGaloisConeNs.artin_galois_eq_lem_3232]; exact (U.norm_le i).1
  have h_step_hyp_57758 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (k • z)) ≤ ρ := by
    rw [ArtinGaloisConeNs.artin_galois_eq_lem_3232, ArtinGaloisConeNs.convex_measure_mem_lem_478]; exact hz.2
  have h_step_hyp_57474 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ z₂) ≤ ρ + U.θ := (ArtinGaloisConeNs.artin_galois_eq_lem_3232 _).trans_le h_le_hyp_1312
  have polynomialRingsDef_692 := (ArtinGaloisConeNs.abs_le_lem_1784 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) h_mem_hyp_3806 hM (h_step_hyp_47640 h_step_hyp_55076 h_step_hyp_38198)
    (h_step_hyp_47640 h_step_hyp_51108 h_step_hyp_55258)).trans (mul_le_mul ((convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add detDef_12 derivDef_74)) convexMeasureDef_96
      dist_nonneg (by linarith))
  have artin_galois_le_lem_2234 := (ArtinGaloisConeNs.abs_le_lem_1288 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) (n := U.s.IsConvexMeasureExistsPred2) hM hM₂
    (h_step_hyp_47640 h_step_hyp_51108 h_step_hyp_55258)).trans (mul_le_mul ((ArtinGaloisConeNs.convex_measure_le_lem_1508 _ _).trans (add_le_add h_step_hyp_48366 h_step_hyp_57474))
      h_step_hyp_2270 dist_nonneg (by linarith))
  have sc := (ArtinGaloisConeNs.abs_le_lem_1784 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) h_mem_hyp_3806 hM₂ h_step_hyp_55258 h_step_hyp_38198).trans
    (mul_le_mul ((dist_comm _ _).le.trans derivDef_74) h_step_hyp_16816 dist_nonneg h_ne_zero_hyp_2022)
  have sd := (ArtinGaloisConeNs.abs_le_lem_1288 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) (n := U.s.IsConvexMeasureExistsPred2) hM₂ hM
    h_step_hyp_38198).trans (mul_le_mul h_step_hyp_57758 ((dist_comm _ _).le.trans h_step_hyp_2270) dist_nonneg h_lt_hyp_894)
  have key : (U.θ + U.θ) * (1 / 2) + (ρ + (ρ + U.θ)) * U.θ + U.θ * (1 / 2 + U.θ) + ρ * U.θ ≤
      9 * U.θ * (ρ + U.θ + 1) := by
    nlinarith [mul_nonneg h_ne_zero_hyp_2022 h_lt_hyp_894, mul_nonneg h_ne_zero_hyp_2022 h_ne_zero_hyp_2022]
  linarith [(abs_le.1 polynomialRingsDef_692).1, (abs_le.1 polynomialRingsDef_692).2, (abs_le.1 artin_galois_le_lem_2234).1, (abs_le.1 artin_galois_le_lem_2234).2, (abs_le.1 sc).1,
    (abs_le.1 sc).2, (abs_le.1 sd).1, (abs_le.1 sd).2]

end ArtinGaloisConeNs2
end ArtinDedekindLSeries.ArtinGaloisNs748
