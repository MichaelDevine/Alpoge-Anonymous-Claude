module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmeticEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ConvexMeasure.FieldIntegrableLe2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

namespace ArtinGaloisConeNs4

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

theorem artin_galois_prop_lem_532 {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18) {A : ℝ≥0} {ρ θ E : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {y z u w y' z' u' w' : FilteredRingGrading 𝔏} (ideal_norm_ideal_iff_lem : IsCardLePred12 y) (submoduleDef_248 : IsCardLePred12 z) (matrix_linear_eq_lem_2250 : IsCardLePred12 u)
    (mvpolyPolyDef_574 : IsCardLePred12 w) (h_step_hyp_27168 : IsCardLePred12 y') (h_step_hyp_3982 : IsCardLePred12 z') (h_step_hyp_19446 : IsCardLePred12 u') (h_step_hyp_52058 : IsCardLePred12 w')
    (matrix_exists_lem_224 : dist y y' ≤ θ) (mvpoly_poly_tot_deg_le_lem_236 : dist z z' ≤ θ) (du : dist u u' ≤ θ) (abs_lt_lem_58 : dist w w' ≤ θ)
    (ny : norm_integral_eq_of_measurable_lem y' ≤ ρ) (core_arithmetic_le_of_norm_lem_4 : norm_integral_eq_of_measurable_lem u' ≤ ρ) (nz : norm_integral_eq_of_measurable_lem z ≤ ρ) (normSumDef_16 : norm_integral_eq_of_measurable_lem w ≤ ρ)
    (h' : S.wittSubspaceDef_534 Λ (y' ⊞₂ z') (S.R Λ (A • (u' ⊞₂ w'))) ≤
      S.wittSubspaceDef_534 Λ y' (S.R Λ (A • u')) + S.wittSubspaceDef_534 Λ z' (S.R Λ (A • (u' ⊞₂ w'))) + E) :
    S.wittSubspaceDef_534 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.wittSubspaceDef_534 Λ y (S.R Λ (A • u)) + S.wittSubspaceDef_534 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        (E + A * θ * (20 * ρ + 10 * θ)) := by
  have IsConvexMeasureExistsPred82 : Λ ∈ S.Z := S.val_fld_1920 hΛ
  have IsCoreArithmeticLtPred24 : ∀ {a b : FilteredRingGrading 𝔏}, IsCardLePred12 a → IsCardLePred12 b → IsCardLePred12 (a ⊞₂ b) := fun ha hb => by
    unfold IsCardLePred12 at *
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, ha, hb, add_zero]
  have cs : ∀ {a : FilteredRingGrading 𝔏}, IsCardLePred12 a → IsCardLePred12 (A • a) := fun ha => CoreArithmeticNs3676.core_arithmetic_le_lem_5044 ha A
  have mem : ∀ {a : FilteredRingGrading 𝔏}, IsCardLePred12 a → S.R Λ a ∈ S.Z := fun ha => S.prop_fld_256 Λ hΛ _ ha
  have tendsto_abs_eventually_lem_6 : ∀ {a : FilteredRingGrading 𝔏}, IsCardLePred12 a → dist (S.R Λ (A • a)) Λ = A * norm_integral_eq_of_measurable_lem a := fun ha => by
    rw [S.prop_fld_974 Λ hΛ _ (cs ha), CoreArithmeticNs3666.convex_measure_eq_lem_6884]
  have h_step_hyp_52248 : ∀ {a b : FilteredRingGrading 𝔏}, IsCardLePred12 a → IsCardLePred12 b →
      dist (S.R Λ (A • a)) (S.R Λ (A • b)) ≤ A * dist a b := fun ha hb => by
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact S.prop_fld_1100 Λ hΛ _ _ (cs ha) (cs hb)
  have norm_le_lem : (0 : ℝ) ≤ A := A.2
  have h_le_hyp_10508 : norm_integral_eq_of_measurable_lem y ≤ ρ + θ := by linarith [combinatorics_graph_le_lem_1850 y y']
  have h_exists_hyp_376 : norm_integral_eq_of_measurable_lem z' ≤ ρ + θ := by linarith [combinatorics_graph_le_lem_1850 z' z, dist_comm z z']
  have h_step_hyp_37106 : norm_integral_eq_of_measurable_lem (u ⊞₂ w) ≤ 2 * ρ + θ := by
    linarith [convex_measure_le_lem_1508 u w, combinatorics_graph_le_lem_1850 u u']
  have h_step_hyp_6420 : norm_integral_eq_of_measurable_lem (u' ⊞₂ w') ≤ 2 * ρ + θ := by
    linarith [convex_measure_le_lem_1508 u' w', combinatorics_graph_le_lem_1850 w' w, dist_comm w w']
  have h_step_hyp_14870 : norm_integral_eq_of_measurable_lem (y' ⊞₂ z') ≤ 2 * ρ + θ := by linarith [convex_measure_le_lem_1508 y' z']
  have h_step_hyp_59796 : dist (y ⊞₂ z) (y' ⊞₂ z') ≤ 2 * θ := by linarith [convex_measure_eq_lem_7224 y z y' z']
  have h_step_hyp_63390 : dist (u ⊞₂ w) (u' ⊞₂ w') ≤ 2 * θ := by linarith [convex_measure_eq_lem_7224 u w u' w']
  have matrix_linear_eq_lem_13958 := abs_le_lem_1784 S IsConvexMeasureExistsPred82 (mem (cs (IsCoreArithmeticLtPred24 matrix_linear_eq_lem_2250 mvpolyPolyDef_574))) (IsCoreArithmeticLtPred24 ideal_norm_ideal_iff_lem submoduleDef_248) (IsCoreArithmeticLtPred24 h_step_hyp_27168 h_step_hyp_3982)
  rw [tendsto_abs_eventually_lem_6 (IsCoreArithmeticLtPred24 matrix_linear_eq_lem_2250 mvpolyPolyDef_574)] at matrix_linear_eq_lem_13958
  have h_eq_hyp_3042 := matrix_linear_eq_lem_13958.trans (mul_le_mul h_step_hyp_59796 (mul_le_mul_of_nonneg_left h_step_hyp_37106 norm_le_lem)
    (mul_nonneg norm_le_lem (convex_measure_eq_zero_lem_728 _)) (by linarith))
  have artin_galois_le_lem_2990 := abs_le_lem_1288 S (n := Λ) (mem (cs (IsCoreArithmeticLtPred24 matrix_linear_eq_lem_2250 mvpolyPolyDef_574))) (mem (cs (IsCoreArithmeticLtPred24 h_step_hyp_19446 h_step_hyp_52058))) (IsCoreArithmeticLtPred24 h_step_hyp_27168 h_step_hyp_3982)
  have h_step_hyp_51946 := artin_galois_le_lem_2990.trans (mul_le_mul h_step_hyp_14870 ((h_step_hyp_52248 (IsCoreArithmeticLtPred24 matrix_linear_eq_lem_2250 mvpolyPolyDef_574) (IsCoreArithmeticLtPred24 h_step_hyp_19446 h_step_hyp_52058)).trans
    (mul_le_mul_of_nonneg_left h_step_hyp_63390 norm_le_lem)) dist_nonneg (by linarith))
  have mvpoly_poly_eq_lem_1066 := abs_le_lem_1784 S IsConvexMeasureExistsPred82 (mem (cs h_step_hyp_19446)) h_step_hyp_27168 ideal_norm_ideal_iff_lem
  rw [tendsto_abs_eventually_lem_6 h_step_hyp_19446] at mvpoly_poly_eq_lem_1066
  have h_eq_hyp_6060 := mvpoly_poly_eq_lem_1066.trans (mul_le_mul ((dist_comm y' y).trans_le matrix_exists_lem_224) (mul_le_mul_of_nonneg_left core_arithmetic_le_of_norm_lem_4 norm_le_lem)
    (mul_nonneg norm_le_lem (convex_measure_eq_zero_lem_728 _)) hθ)
  have core_arithmetic_exists_lem_920 := abs_le_lem_1288 S (n := Λ) (mem (cs h_step_hyp_19446)) (mem (cs matrix_linear_eq_lem_2250)) ideal_norm_ideal_iff_lem
  have h_eq_hyp_8640 := core_arithmetic_exists_lem_920.trans (mul_le_mul h_le_hyp_10508 ((h_step_hyp_52248 h_step_hyp_19446 matrix_linear_eq_lem_2250).trans
    (mul_le_mul_of_nonneg_left ((dist_comm u' u).trans_le du) norm_le_lem)) dist_nonneg (by linarith))
  have coreArithmeticDef_570 := abs_le_lem_1784 S IsConvexMeasureExistsPred82 (mem (cs (IsCoreArithmeticLtPred24 h_step_hyp_19446 h_step_hyp_52058))) h_step_hyp_3982 submoduleDef_248
  rw [tendsto_abs_eventually_lem_6 (IsCoreArithmeticLtPred24 h_step_hyp_19446 h_step_hyp_52058)] at coreArithmeticDef_570
  have h_eq_hyp_5162 := coreArithmeticDef_570.trans (mul_le_mul ((dist_comm z' z).trans_le mvpoly_poly_tot_deg_le_lem_236) (mul_le_mul_of_nonneg_left h_step_hyp_6420 norm_le_lem)
    (mul_nonneg norm_le_lem (convex_measure_eq_zero_lem_728 _)) hθ)
  have eg := abs_le_lem_1288 S (n := Λ) (mem (cs (IsCoreArithmeticLtPred24 h_step_hyp_19446 h_step_hyp_52058))) (mem (cs (IsCoreArithmeticLtPred24 matrix_linear_eq_lem_2250 mvpolyPolyDef_574))) submoduleDef_248
  have h_eq_hyp_9838 := eg.trans (mul_le_mul nz ((h_step_hyp_52248 (IsCoreArithmeticLtPred24 h_step_hyp_19446 h_step_hyp_52058) (IsCoreArithmeticLtPred24 matrix_linear_eq_lem_2250 mvpolyPolyDef_574)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le h_step_hyp_63390) norm_le_lem)) dist_nonneg hρ)
  have hfin : 2 * θ * (A * (2 * ρ + θ)) + (2 * ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) +
      (ρ + θ) * (A * θ) + θ * (A * (2 * ρ + θ)) + ρ * (A * (2 * θ)) ≤
      A * θ * (20 * ρ + 10 * θ) := by
    nlinarith [mul_nonneg (mul_nonneg norm_le_lem hθ) hρ, mul_nonneg (mul_nonneg norm_le_lem hθ) hθ]
  linarith [(abs_sub_le_iff.1 h_eq_hyp_3042).1, (abs_sub_le_iff.1 h_step_hyp_51946).1, (abs_sub_le_iff.1 h_eq_hyp_6060).1,
    (abs_sub_le_iff.1 h_eq_hyp_8640).1, (abs_sub_le_iff.1 h_eq_hyp_5162).1, (abs_sub_le_iff.1 h_eq_hyp_9838).1]

end h_step_hyp_53812
section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem artin_galois_eq_lem_1984 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact h.W.convex_measure_eq_lem_4974 g x y

theorem artin_galois_eq_lem_5752 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (t : ℝ≥0) (x : h.W.M.F) : g • (t • x) = t • (g • x) := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact h.W.convex_measure_eq_lem_4068 g t x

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

theorem artin_galois_eq_lem_3274 (t : ℝ≥0) (x : h.W.M.F) : (injDef_80 h).φ (t • x) = t • (injDef_80 h).φ x :=
  ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 (computable_eq_lem_48 (artin_galois_eq_lem_2234 h)) (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h) Unit A) t x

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

end Block
end ArtinGaloisConeNs4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ConvexMeasureNs30

theorem core_arithmetic_prop_lem_12 (U : ConvexMeasureNs30 h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z →
      ConvexMeasurePermNs h.toExt ρ w → CoreArithmeticNs1634 h.toExt {y, u} {z, w} →
        U.s.prodDef_4.b (y ⊞₂ z) (U.s.prodDef_4.nu_2 (A • (u ⊞₂ w))) ≤
          U.s.prodDef_4.b y (U.s.prodDef_4.nu_2 (A • u)) + U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (A • (u ⊞₂ w))) + A * γ := by
  intro y u h_step_hyp_306 z w hz hw hap
  obtain ⟨hy0, hu0, i, g, hyg, h_step_hyp_2964⟩ := h_step_hyp_306
  obtain ⟨k, I, J, matrix_eq_zero_lem_168, -, hA, hB⟩ := disjoint_exists_lem_62 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_mvpoly_poly_hyp_4, -⟩ := hA y (by simp)
  obtain ⟨hku, -⟩ := hA u (by simp)
  have h_step_hyp_56120 : ConvexMeasureConeNs26 J (k • z) := hB z (by simp)
  have h_le_hyp_5788 : ConvexMeasureConeNs26 J (k • w) := hB w (by simp)
  have h_lt_hyp_894 : 0 ≤ ρ := (convex_measure_eq_zero_lem_728 z).trans hz.2
  have h_ne_zero_hyp_2022 : 0 ≤ U.θ := U.val_fld_6056.le
  have h_eq_hyp_9790 : ∀ Y X : h.W.M.F,
      U.s.prodDef_4.b (k • Y) (U.s.prodDef_4.nu_2 (k • X)) = U.s.prodDef_4.b Y (U.s.prodDef_4.nu_2 X) := fun Y X => by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_2948, ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_3396]
  rw [← h_eq_hyp_9790 (y ⊞₂ z), ← h_eq_hyp_9790 y, ← h_eq_hyp_9790 z]
  simp only [ArtinGaloisConeNs4.artin_galois_eq_lem_1984, ArtinGaloisConeNs4.artin_galois_eq_lem_5752]
  rw [ArtinGaloisConeNs4.artin_galois_eq_lem_6814, ArtinGaloisConeNs4.artin_galois_eq_lem_6814, ArtinGaloisConeNs4.artin_galois_eq_lem_6814]
  simp only [ArtinGaloisConeNs4.artin_galois_eq_lem_638, ArtinGaloisConeNs4.artin_galois_eq_lem_3274]
  have matrix_linear_eq_lem_13028 : (k • z).integrable_integral_eq_of_tendsto_lem = 0 := by rw [ArtinGaloisConeNs4.artin_galois_eq_lem_5992]; exact hz.1
  have hw1 : (k • w).integrable_integral_eq_of_tendsto_lem = 0 := by rw [ArtinGaloisConeNs4.artin_galois_eq_lem_5992]; exact hw.1
  obtain ⟨z₂, h_step_hyp_44324, h_step_hyp_52006, h_step_hyp_13794, h_step_hyp_36270⟩ := convex_measure_exists_lem_492 h.toExt matrix_linear_eq_lem_13028 h_step_hyp_56120 U.val_fld_6056
  obtain ⟨w₂, h_step_hyp_26480, h_step_hyp_22358, h_step_hyp_28808, h_step_hyp_6308⟩ := convex_measure_exists_lem_492 h.toExt hw1 h_le_hyp_5788 U.val_fld_6056
  obtain ⟨J₀, hJ₀⟩ := ArtinGaloisConeNs4.core_arithmetic_prop_lem_2340 U.s.IsSchemesCurvesNeZeroPred10 (fun z hz => (U.s.log_eventually_lem_8 z hz).imp fun _ hI => hI.2)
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
      rw [ArtinGaloisConeNs4.artin_galois_eq_lem_5992, ArtinGaloisConeNs4.artin_galois_eq_lem_9690]
      exact hxc
    have artin_galois_eq_lem_2998 : ConvexMeasureExactNs (σ • (injDef_80 h.toExt).φ x) a := by
      refine ArtinGaloisConeNs4.artin_galois_eq_lem_4188 σ ?_
      rw [h_step_hyp_36114 x hxJ]
      exact ArtinGaloisConeNs4.artin_galois_eq_lem_4188 convexMeasureDef_456 ha
    have IsCombinatoricsGraphLePred60 : norm_integral_eq_of_measurable_lem (σ • (injDef_80 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [ArtinGaloisConeNs4.convex_measure_mem_lem_478, ArtinGaloisConeNs4.artin_galois_eq_lem_3232]
      exact hxn
    refine ⟨artinGaloisDef_132, ⟨a, artin_galois_eq_lem_2998⟩, IsCombinatoricsGraphLePred60, fun c hc => ⟨CoreArithmeticNs3676.core_arithmetic_le_lem_5044 artinGaloisDef_132 c, ⟨c * a, artin_galois_eq_lem_2998.smul c⟩, ?_, val_fld_1388,
      h_norm_le_hyp_172, ArtinGaloisConeNs4.artin_galois_prop_lem_2908 (h_le_hyp_6006 x hxJ) c⟩⟩
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact (mul_le_mul_of_nonneg_left IsCombinatoricsGraphLePred60 c.2).trans hc
  have h_le_hyp_1312 : norm_integral_eq_of_measurable_lem z₂ ≤ ρ + U.θ := by
    linarith [ArtinGaloisConeNs4.combinatorics_graph_le_lem_1850 z₂ (k • z), ArtinGaloisConeNs4.convex_measure_mem_lem_478 k z, hz.2, dist_comm z₂ (k • z)]
  have h_le_hyp_2106 : norm_integral_eq_of_measurable_lem w₂ ≤ ρ + U.θ := by
    linarith [ArtinGaloisConeNs4.combinatorics_graph_le_lem_1850 w₂ (k • w), ArtinGaloisConeNs4.convex_measure_mem_lem_478 k w, hw.2, dist_comm w₂ (k • w)]
  obtain ⟨h_step_hyp_26626, h_step_hyp_36040, h_step_hyp_19282, h_step_hyp_3240⟩ := log_eventually_lem_8 z₂ h_step_hyp_13794 h_step_hyp_44324 h_step_hyp_52006 h_le_hyp_1312
  obtain ⟨h_step_hyp_30508, -, h_step_hyp_48072, h_step_hyp_12782⟩ := log_eventually_lem_8 w₂ h_step_hyp_28808 h_step_hyp_26480 h_step_hyp_22358 h_le_hyp_2106
  have h_step_hyp_46752 : IsCardLePred12 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) := (U.IsCoreArithmeticMemPred22.1 _ (U.mem i).1).1
  have h_le_hyp_7556 : IsCardLePred12 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) := by
    have e := (U.IsCoreArithmeticMemPred22.1 _ (U.mem i).2.1).1
    unfold IsCardLePred12 at e ⊢
    rw [FilteredRingGrading.integral_le_lem_12] at e
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.ideal_prime_card_le_lem_2
    have h_ne_zero_hyp_1368 : (A : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_left h_ne_zero_hyp_1368
  have hst := CoreArithmeticNs3676.CoreArithmeticNs50.core_arithmetic_prop_lem_12 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) U.s.artin_galois_mem_lem_414 U.schemes_curves_eq_lem_248 U.IsCoreArithmeticMemPred22 U.adm
    (ρ := ρ + U.θ) (U.mem i).2.2.1 h_le_hyp_7556 h_step_hyp_26626 h_step_hyp_36040 h_step_hyp_19282 h_step_hyp_30508 h_step_hyp_48072 (h_step_hyp_12782 A U.core_arithmetic_le_lem_2526) U.convex_measure_le_lem_750
    (h_step_hyp_3240 U.t U.matrix_linear_le_lem_810) U.tot_deg_le_lem_36 U.prop_fld_2326
  have h_step_hyp_40848 : σ • (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 = (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 :=
    h_step_hyp_42960 _ (U.abs_eq_zero_fld i).1
  have h_step_hyp_61614 : σ • (injDef_80 h.toExt).φ (U.val_fld_2370 i).2 = (injDef_80 h.toExt).φ (U.val_fld_2370 i).2 :=
    h_step_hyp_42960 _ (U.abs_eq_zero_fld i).2
  have e1 : (injDef_80 h.toExt).φ (U.val_fld_2370 i).1 ⊞₂ σ • (injDef_80 h.toExt).φ z₂ =
      σ • ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1 ⊞₂ (injDef_80 h.toExt).φ z₂) := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_1984, h_step_hyp_40848]
  have e2 : A • ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2 ⊞₂ σ • (injDef_80 h.toExt).φ w₂) =
      σ • (A • ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2 ⊞₂ (injDef_80 h.toExt).φ w₂)) := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_5752, ArtinGaloisConeNs4.artin_galois_eq_lem_1984, h_step_hyp_61614]
  rw [e1, e2, ArtinGaloisConeNs4.artin_galois_eq_lem_3372 σ h_step_hyp_50652, ArtinGaloisConeNs4.artin_galois_eq_lem_3372 σ h_step_hyp_50652] at hst
  have IsTensorLiouvilleLePred : ∀ x : h.W.M.F, x.integrable_integral_eq_of_tendsto_lem = 0 → IsCardLePred12 ((injDef_80 h.toExt).φ (k • x)) := fun x hx => by
    show ((injDef_80 h.toExt).φ (k • x)).integrable_integral_eq_of_tendsto_lem = 0
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_9690, ArtinGaloisConeNs4.artin_galois_eq_lem_5992]
    exact hx
  have mvpoly_poly_coeff_le_lem_92 : ∀ x : h.W.M.F, IsCardLePred12 x → IsCardLePred12 ((injDef_80 h.toExt).φ x) := fun x hx => by
    show ((injDef_80 h.toExt).φ x).integrable_integral_eq_of_tendsto_lem = 0
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_9690]
    exact hx
  have detDef_12 : dist ((injDef_80 h.toExt).φ (k • y)) ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) ≤ U.θ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_zero_lem_92, h_mvpoly_poly_hyp_4]
    have e : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← ArtinGaloisConeNs4.artin_galois_eq_zero_lem_874 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • y) (ℓ i).1 (U.val_fld_2370 i).1, (U.sum_ne_zero_of_abs_lem i).1, dist_comm (ℓ i).1 (U.val_fld_2370 i).1]
  have matrix_linear_eq_lem_1834 : dist ((injDef_80 h.toExt).φ (k • u)) ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) ≤ U.θ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_zero_lem_92, hku]
    have e : dist (g⁻¹ • u) (ℓ i).2 = dist u (g • (ℓ i).2) := by
      rw [← ArtinGaloisConeNs4.artin_galois_eq_zero_lem_874 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • u) (ℓ i).2 (U.val_fld_2370 i).2, (U.sum_ne_zero_of_abs_lem i).2, dist_comm (ℓ i).2 (U.val_fld_2370 i).2]
  have derivDef_74 : dist ((injDef_80 h.toExt).φ (k • z)) ((injDef_80 h.toExt).φ z₂) ≤ U.θ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_zero_lem_92]; exact h_step_hyp_36270
  have matrixLinearDef_622 : dist ((injDef_80 h.toExt).φ (k • w)) ((injDef_80 h.toExt).φ w₂) ≤ U.θ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_zero_lem_92]; exact h_step_hyp_6308
  have coreArithmeticDef_1150 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (U.val_fld_2370 i).1) ≤ ρ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_3232]; exact (U.norm_le i).1
  have wittSubspaceDef_592 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) ≤ ρ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_3232]; exact (U.norm_le i).2
  have h_step_hyp_61738 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (k • z)) ≤ ρ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_3232, ArtinGaloisConeNs4.convex_measure_mem_lem_478]; exact hz.2
  have h_norm_hyp_138 : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (k • w)) ≤ ρ := by
    rw [ArtinGaloisConeNs4.artin_galois_eq_lem_3232, ArtinGaloisConeNs4.convex_measure_mem_lem_478]; exact hw.2
  have ht := ArtinGaloisConeNs4.artin_galois_prop_lem_532 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) U.s.artin_galois_mem_lem_414 h_lt_hyp_894 h_ne_zero_hyp_2022 (IsTensorLiouvilleLePred y hy0) (IsTensorLiouvilleLePred z hz.1)
    (IsTensorLiouvilleLePred u hu0) (IsTensorLiouvilleLePred w hw.1) h_step_hyp_46752 (mvpoly_poly_coeff_le_lem_92 z₂ h_step_hyp_44324) h_le_hyp_7556 (mvpoly_poly_coeff_le_lem_92 w₂ h_step_hyp_26480) detDef_12 derivDef_74 matrix_linear_eq_lem_1834 matrixLinearDef_622 coreArithmeticDef_1150 wittSubspaceDef_592 h_step_hyp_61738 h_norm_hyp_138 hst
  linarith [ht, hγ]

end ConvexMeasureNs30
end ArtinDedekindLSeries.ArtinGaloisNs748
