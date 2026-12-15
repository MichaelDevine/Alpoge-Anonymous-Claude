module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart106
public import Proofs.CoreArithmetic.CoreArithmeticNs3790MonoExists14
public import Proofs.CoreArithmetic.CoreArithmeticNs1404CoreArithmeticLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open scoped NNReal

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]

def IsComputableExistsPred12 (Y : Finset (FilteredRingGrading 𝔏)) (P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏)) (r : ℝ) : Prop :=
  (∀ y ∈ Y, IsCardLePred12 y ∧ norm_integral_eq_of_measurable_lem y ≤ r) ∧ ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ IsCoreArithmeticExistsPred342 p.2

def IsAbsLePred120 (Y : Finset (FilteredRingGrading 𝔏)) (r' κ : ℝ) (ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)) : Prop :=
  ∀ z ∈ ConvexMeasureNs1540, IsCardLePred12 z ∧ IsCoreArithmeticExistsPred342 z ∧ norm_integral_eq_of_measurable_lem z ≤ r' ∧ ∀ y ∈ Y, |tensorLiouvilleDef_126 y z| ≤ κ

namespace CoreArithmeticNs3676

structure CoreArithmeticNs50 (S : CoreArithmeticNs3676 𝔏 X) (ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)) (Y : Finset (FilteredRingGrading 𝔏))
    (P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏)) (e ε : ℝ) (Λ : X) : Prop where
  abelian_heights_le_lem_226 : ∀ μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2, ∀ y ∈ Y, S.wittSubspaceDef_534 Λ y μ ≤ e
  abs_mem_fld : ∀ μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2, ∀ p ∈ P, |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε

namespace Choice

open ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3676.CoreArithmeticNs3790

variable (S : CoreArithmeticNs3676 𝔏 X)

variable {Y : Finset (FilteredRingGrading 𝔏)} {P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏)} {ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)} {r r' κ : ℝ}

theorem core_arithmetic_le_lem_1676 (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {y : FilteredRingGrading 𝔏} (hy : y ∈ Y)
    (hyc : IsCardLePred12 y) {z : FilteredRingGrading 𝔏} (hz : z ∈ ConvexMeasureNs1540) : -κ ≤ S.wittSubspaceDef_534 n y (S.R n z) := by
  obtain ⟨deriv_card_coeff_prop_lem, -, -, h_step_hyp_61178⟩ := hA z hz
  have h1 := S.prop_fld_608 n hn y z hyc deriv_card_coeff_prop_lem
  have h2 := (abs_le.mp (h_step_hyp_61178 y hy)).1
  simp only [wittSubspaceDef_534]
  linarith

theorem core_arithmetic_le_lem_5188 (hL : IsComputableExistsPred12 Y P r) (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) (hκ : 0 ≤ κ) {Λ : X}
    (hΛ : Λ ∈ S.ComplexAnalyticNs18) {μ : X} (hμ : μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2) {y : FilteredRingGrading 𝔏} (hy : y ∈ Y) :
    -(2 * κ) ≤ S.wittSubspaceDef_534 Λ y μ := by
  have hyc := (hL.1 y hy).1
  rcases core_arithmetic_exists_lem_1300 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · simp only [wittSubspaceDef_534, sub_self]
    linarith
  · linarith [core_arithmetic_le_lem_1676 S hA hΛ hy hyc hz]
  · obtain ⟨deriv_card_coeff_prop_lem, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 Λ hΛ z deriv_card_coeff_prop_lem a ha
    have h1 := core_arithmetic_le_lem_1676 S hA hΛ hy hyc hz
    have h2 := core_arithmetic_le_lem_1676 S hA hn1 hy hyc hw
    simp only [wittSubspaceDef_534] at h1 h2 ⊢
    linarith

theorem core_arithmetic_le_lem_2886 (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) (hr' : 0 ≤ r') {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18)
    {μ : X} (hμ : μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2) : dist μ Λ ≤ 2 * r' := by
  rcases core_arithmetic_exists_lem_1300 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · rw [dist_self]
    linarith
  · obtain ⟨deriv_card_coeff_prop_lem, -, hzr, -⟩ := hA z hz
    rw [S.prop_fld_974 Λ hΛ z deriv_card_coeff_prop_lem]
    linarith
  · obtain ⟨deriv_card_coeff_prop_lem, ⟨a, ha⟩, hzr, -⟩ := hA z hz
    obtain ⟨hwc, -, hwr, -⟩ := hA w hw
    have hn1 : S.R Λ z ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 Λ hΛ z deriv_card_coeff_prop_lem a ha
    have h := dist_triangle (S.R (S.R Λ z) w) (S.R Λ z) Λ
    rw [S.prop_fld_974 _ hn1 w hwc, S.prop_fld_974 Λ hΛ z deriv_card_coeff_prop_lem] at h
    linarith

theorem abs_le_lem_1622 (hL : IsComputableExistsPred12 Y P r) (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18) {μ : X} (hμ : μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2) {p : FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏} (hp : p ∈ P) :
    |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ r * (2 * r') := by
  have h_step_hyp_14174 : ∀ z ∈ ConvexMeasureNs1540, IsCardLePred12 z ∧ IsCoreArithmeticExistsPred342 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have hμB := S.core_arithmetic_subset_lem_14 h_step_hyp_14174 hΛ 2 hμ
  obtain ⟨hy, hu, -⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  have hl := abs_le_lem_290 S (S.prop_fld_256 μ hμB _ huc) (S.prop_fld_256 Λ hΛ _ huc) hyc
  have hd := (S.prop_fld_1878 μ hμB Λ hΛ _ huc).trans (core_arithmetic_le_lem_2886 S hA hr' hΛ hμ)
  exact hl.trans (mul_le_mul hyr hd dist_nonneg hr)

theorem artin_galois_le_of_exp_lem_2 (hL : IsComputableExistsPred12 Y P r) (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) (hr' : 1 ≤ r') {n : X}
    (hn : n ∈ S.ComplexAnalyticNs18) {p : FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏} (hp : p ∈ P) {z : FilteredRingGrading 𝔏} (hz : z ∈ ConvexMeasureNs1540) {e' : ℝ}
    (matrix_linear_eq_zero_lem_1192 : S.wittSubspaceDef_534 n p.2 (S.R n z) ≤ e') (h_le_hyp_9702 : e' + κ ≤ 1) :
    S.b p.1 (S.R n p.2) - (κ + r * (5 * √r' * (e' + κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R n z) p.2) := by
  obtain ⟨hy, hu, combinatoricsGraphDef_132⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  obtain ⟨deriv_card_coeff_prop_lem, hzb, hzr, h_step_hyp_61178⟩ := hA z hz
  have hnz : S.R n z ∈ S.ComplexAnalyticNs18 := by
    obtain ⟨a, ha⟩ := hzb
    exact S.prop_fld_2328 n hn z deriv_card_coeff_prop_lem a ha
  have h_eq_hyp_2426 : S.R n p.2 ∈ S.ComplexAnalyticNs18 := by
    obtain ⟨a, ha⟩ := combinatoricsGraphDef_132
    exact S.prop_fld_2328 n hn _ huc a ha
  have hd := S.core_arithmetic_le_of_abs_lem_14 hn huc deriv_card_coeff_prop_lem combinatoricsGraphDef_132 hzb (h_step_hyp_61178 _ hu) matrix_linear_eq_zero_lem_1192 h_le_hyp_9702 hzr hr'
  have hl := abs_le_lem_290 S (S.prop_fld_256 _ hnz _ huc) (S.prop_fld_256 _ h_eq_hyp_2426 _ deriv_card_coeff_prop_lem) hyc
  have h_step_hyp_29220 := S.prop_fld_608 _ h_eq_hyp_2426 p.1 z hyc deriv_card_coeff_prop_lem
  have hip := (abs_le.mp (h_step_hyp_61178 _ hy)).1
  have hr0 : 0 ≤ r := (dist_nonneg : (0 : ℝ) ≤ dist p.1 0).trans hyr
  have hm := mul_le_mul hyr hd dist_nonneg hr0
  have hl' := (abs_le.mp hl).1
  linarith

theorem core_arithmetic_le_lem_124 (hL : IsComputableExistsPred12 Y P r) (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) {e : ℝ} (he : 0 ≤ e) (h_le_hyp_6378 : e + 2 * κ ≤ 1) {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18)
    (hS1 : ∀ μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2, ∀ y ∈ Y, S.wittSubspaceDef_534 Λ y μ ≤ e) {μ : X} (hμ : μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2)
    {p : FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏} (hp : p ∈ P) :
    S.b p.1 (S.R Λ p.2) - 2 * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R μ p.2) := by
  have hu : p.2 ∈ Y := (hL.2 p hp).2.1
  have huc := (hL.1 _ hu).1
  have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hw0))
  have hmono : r * (5 * √r' * (e + κ) ^ (1 / 4 : ℝ)) ≤ r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hr
  have matrix_linear_le_lem_796 : ∀ z ∈ ConvexMeasureNs1540, S.b p.1 (S.R Λ p.2) - (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R Λ z) p.2) := by
    intro z hz
    have hmem : S.R Λ z ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2 := Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)
    have h := artin_galois_le_of_exp_lem_2 S hL hA hr' hΛ hp hz (hS1 _ hmem _ hu) (by linarith)
    linarith
  rcases core_arithmetic_exists_lem_1300 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · linarith
  · linarith [matrix_linear_le_lem_796 z hz]
  · obtain ⟨deriv_card_coeff_prop_lem, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 Λ hΛ z deriv_card_coeff_prop_lem a ha
    have h1 := hS1 _ hμ _ hu
    have h2 := core_arithmetic_le_lem_1676 S hA hΛ hu huc hz
    have hg : S.wittSubspaceDef_534 (S.R Λ z) p.2 (S.R (S.R Λ z) w) ≤ e + κ := by
      simp only [wittSubspaceDef_534] at h1 h2 ⊢
      linarith
    have h3 := artin_galois_le_of_exp_lem_2 S hL hA hr' hn1 hp hw hg (by linarith)
    rw [show e + κ + κ = e + 2 * κ by ring] at h3
    linarith [matrix_linear_le_lem_796 z hz]

def logDef_16 (Y : Finset (FilteredRingGrading 𝔏)) (P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏)) (a : ℝ) (n : X) : ℝ :=
  a * ∑ y ∈ Y, S.b y n + ∑ p ∈ P, S.b p.1 (S.R n p.2)

theorem core_arithmetic_le_of_card_lem_12 (hL : IsComputableExistsPred12 Y P r) {N H a : ℝ} (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hr : 0 ≤ r) {n : X} (hn : n ∈ S.ComplexAnalyticNs18) (hb : ∀ y ∈ Y, S.b y n ≤ H) :
    logDef_16 S Y P a n ≤ a * (N * H) + N * (H + r * r) := by
  have h1 : ∑ y ∈ Y, S.b y n ≤ N * H := by
    calc ∑ y ∈ Y, S.b y n ≤ ∑ _y ∈ Y, H := Finset.sum_le_sum hb
      _ = Y.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * H := mul_le_mul_of_nonneg_right hY hH
  have h2 : ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ N * (H + r * r) := by
    calc ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ ∑ _p ∈ P, (H + r * r) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hy, hu, -⟩ := hL.2 p hp
          obtain ⟨hyc, hyr⟩ := hL.1 _ hy
          obtain ⟨huc, complex_analytic_ne_zero_lem_68⟩ := hL.1 _ hu
          have hl := abs_le_lem_290 S (S.prop_fld_256 n hn _ huc) (S.val_fld_1920 hn) hyc
          rw [S.prop_fld_974 n hn _ huc] at hl
          have hm := mul_le_mul hyr complex_analytic_ne_zero_lem_68 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
          have core_arithmetic_prop_lem_3428 := hb _ hy
          have hl' := (abs_le.mp hl).2
          linarith
      _ = P.card * (H + r * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (H + r * r) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  simp only [logDef_16]
  linarith

theorem core_arithmetic_le_of_card_lem_16 (hL : IsComputableExistsPred12 Y P r) {N a : ℝ} (hP : (P.card : ℝ) ≤ N) (hr : 0 ≤ r) {o : X}
    (ho : o ∈ S.ComplexAnalyticNs18) (polynomial_rings_eq_lem_496 : ∀ y ∈ Y, S.b y o = 0) : -(N * (r * r)) ≤ logDef_16 S Y P a o := by
  have h1 : ∑ y ∈ Y, S.b y o = 0 := Finset.sum_eq_zero polynomial_rings_eq_lem_496
  have h2 : ∑ _p ∈ P, (-(r * r)) ≤ ∑ p ∈ P, S.b p.1 (S.R o p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hy, hu, -⟩ := hL.2 p hp
    obtain ⟨hyc, hyr⟩ := hL.1 _ hy
    obtain ⟨huc, complex_analytic_ne_zero_lem_68⟩ := hL.1 _ hu
    have hl := abs_le_lem_290 S (S.prop_fld_256 o ho _ huc) (S.val_fld_1920 ho) hyc
    rw [S.prop_fld_974 o ho _ huc, polynomial_rings_eq_lem_496 _ hy] at hl
    have hm := mul_le_mul hyr complex_analytic_ne_zero_lem_68 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
    have hl' := (abs_le.mp hl).1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hP (mul_self_nonneg r)
  simp only [logDef_16]
  rw [h1, mul_zero, zero_add]
  linarith

theorem core_arithmetic_exists_of_card_lem_2 (hL : IsComputableExistsPred12 Y P r) (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {N a e ε : ℝ}
    (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N) (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (ha : 0 ≤ a) (h_le_hyp_6378 : e + 2 * κ ≤ 1)
    (h1 : 2 * N * r * r' + ε / 2 + 2 * κ * N * a ≤ a * e)
    (h2 : 2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * a ≤ ε / 2)
    {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18) (hns : ¬ S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) :
    ∃ μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2, logDef_16 S Y P a Λ + ε / 2 ≤ logDef_16 S Y P a μ := by
  have hdiff : ∀ μ, logDef_16 S Y P a μ - logDef_16 S Y P a Λ =
      a * ∑ y ∈ Y, S.wittSubspaceDef_534 Λ y μ + ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) := by
    intro μ
    simp only [logDef_16, wittSubspaceDef_534, Finset.sum_sub_distrib]
    ring
  have h_le_hyp_3298 := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ 2 * κ)
  have h_le_hyp_12422 : 0 ≤ 2 * κ * N * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  by_cases hS1 : ∀ μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2, ∀ y ∈ Y, S.wittSubspaceDef_534 Λ y μ ≤ e
  · have hS2 : ¬ ∀ μ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2, ∀ p ∈ P,
        |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε := fun h => hns ⟨hS1, h⟩
    push_neg at hS2
    obtain ⟨μ, hμ, p0, hp0, hlt⟩ := hS2
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := fun p (hp : p ∈ P) => core_arithmetic_le_lem_124 S hL hA hr hr' hκ he h_le_hyp_6378 hΛ hS1 hμ hp
    set c := κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) with hc
    have hc0 : 0 ≤ c := by
      have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) hw0))
    have h_le_hyp_2026 : 2 * c ≤ 2 * N * c := by nlinarith
    have h_eq_hyp_6070 : ε < S.b p0.1 (S.R μ p0.2) - S.b p0.1 (S.R Λ p0.2) := by
      rcases lt_abs.mp hlt with h | h
      · exact h
      · have := polynomial_rings_le_of_mvpoly_poly_lem_152 p0 hp0
        linarith
    have hs := Finset.single_le_sum
      (f := fun p => S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2) + 2 * c)
      (fun p hp => by have := polynomial_rings_le_of_mvpoly_poly_lem_152 p hp; linarith) hp0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hPc := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * c)
    have h_step_hyp_6388 : ∑ _y ∈ Y, (-(2 * κ)) ≤ ∑ y ∈ Y, S.wittSubspaceDef_534 Λ y μ :=
      Finset.sum_le_sum fun y hy => core_arithmetic_le_lem_5188 S hL hA hκ hΛ hμ hy
    rw [Finset.sum_const, nsmul_eq_mul] at h_step_hyp_6388
    have h_le_hyp_8424 := mul_le_mul_of_nonneg_left h_step_hyp_6388 ha
    have h_le_hyp_11084 := mul_le_mul_of_nonneg_left h_le_hyp_3298 ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith
  · push_neg at hS1
    obtain ⟨μ, hμ, sumDef_200, hy0, hlt⟩ := hS1
    have hs := Finset.single_le_sum (f := fun y => S.wittSubspaceDef_534 Λ y μ + 2 * κ)
      (fun y hy => by have := core_arithmetic_le_lem_5188 S hL hA hκ hΛ hμ hy; linarith) hy0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsP : ∑ _p ∈ P, (-(r * (2 * r'))) ≤
        ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (abs_le_lem_1622 S hL hA hr (by linarith) hΛ hμ hp)).1
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsP
    have h_prod_le_hyp_18 := mul_le_mul_of_nonneg_right hP (mul_nonneg hr (by linarith) : (0 : ℝ) ≤ r * (2 * r'))
    have hgs : e - 2 * κ * N ≤ ∑ y ∈ Y, S.wittSubspaceDef_534 Λ y μ := by linarith
    have h_le_hyp_8424 := mul_le_mul_of_nonneg_left hgs ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith

end Choice

theorem core_arithmetic_prop_of_card_lem_26 (S : CoreArithmeticNs3676 𝔏 X) (o : X) (Y : Finset (FilteredRingGrading 𝔏)) (P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏))
    (ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ)
    (ho : o ∈ S.ComplexAnalyticNs18) (hL : IsComputableExistsPred12 Y P r) (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hA : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) (hH : ∀ n ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 o (2 * K), ∀ y ∈ Y, S.b y n ≤ H)
    (polynomial_rings_eq_lem_496 : ∀ y ∈ Y, S.b y o = 0) (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r') (h_ne_zero_hyp_280 : 0 ≤ H)
    (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (he : 0 < e) (h_le_hyp_11620 : e ≤ (ε / (40 * N * r * r')) ^ 4) (hκ : 0 ≤ κ)
    (hK1 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    ∃ Λ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 o (2 * K), S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ := by
  obtain ⟨h_le_hyp_6378, h1, h2, h_eq_hyp_6070⟩ := CoreArithmeticNs1404.core_arithmetic_le_lem_1926 hN hr hr' h_ne_zero_hyp_280 hε prop_fld_734 he h_le_hyp_11620 hκ hK1 hK2
  have h_step_hyp_14174 : ∀ z ∈ ConvexMeasureNs1540, IsCardLePred12 z ∧ IsCoreArithmeticExistsPred342 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have ha0 : 0 ≤ 8 * N * r * r' / e :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) he.le
  have hr0 : 0 ≤ r := by linarith
  have card_le_lem_1152 : ∀ k ≤ K, (∃ Λ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 o (2 * K), S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) ∨
      ∃ Λ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 o (2 * k), Choice.logDef_16 S Y P (8 * N * r * r' / e) o + k * (ε / 2) ≤
        Choice.logDef_16 S Y P (8 * N * r * r' / e) Λ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr ⟨o, Set.mem_singleton o, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨Λ, hΛ, hΨ⟩
      · exact Or.inl h
      · by_cases hst : S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ
        · exact Or.inl ⟨Λ, CoreArithmeticNs3790.mono_exists_lem_14 S ConvexMeasureNs1540 o (by omega) hΛ, hst⟩
        · obtain ⟨μ, hμ, h_step_hyp_22024⟩ := Choice.core_arithmetic_exists_of_card_lem_2 S hL hA hY hP hN hr0 hr' hκ he.le
            ha0 h_le_hyp_6378 h1 h2 (S.core_arithmetic_subset_lem_14 h_step_hyp_14174 ho _ hΛ) hst
          refine Or.inr ⟨μ, ?_, ?_⟩
          · have h := CoreArithmeticNs3790.core_arithmetic_subset_lem_42 S ConvexMeasureNs1540 hΛ 2 hμ
            rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
          · push_cast
            linarith
  rcases card_le_lem_1152 K le_rfl with h | ⟨Λ, hΛ, hΨ⟩
  · exact h
  · exfalso
    have mvpoly_poly_ideal_exists_lem_42 := Choice.core_arithmetic_le_of_card_lem_12 S hL hY hP h_ne_zero_hyp_280 ha0 hr0 (S.core_arithmetic_subset_lem_14 h_step_hyp_14174 ho _ hΛ) (hH Λ hΛ)
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := Choice.core_arithmetic_le_of_card_lem_16 S hL (a := 8 * N * r * r' / e) hP hr0 ho polynomial_rings_eq_lem_496
    linarith

theorem finrank_exists_of_submodule_lem_16 : ∃ C : ℝ, 0 < C ∧
    ∀ (S : CoreArithmeticNs3676 𝔏 X) (o : X) (Y : Finset (FilteredRingGrading 𝔏)) (P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏))
      (ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ),
      o ∈ S.ComplexAnalyticNs18 →
      IsComputableExistsPred12 Y P r → (Y.card : ℝ) ≤ N → (P.card : ℝ) ≤ N → IsAbsLePred120 Y r' κ ConvexMeasureNs1540 →
      (∀ n ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 o (2 * K), ∀ y ∈ Y, S.b y n ≤ H) →
      (∀ y ∈ Y, S.b y o = 0) →
      1 ≤ N → 1 ≤ r → 1 ≤ r' → 0 ≤ H → 0 < ε → ε ≤ 1 → 0 < e →
      e ≤ (ε / (40 * N * r * r')) ^ 4 → 0 ≤ κ →
      C * (N * (H + 1) * r * r' / e) ^ C * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 →
      C * (N * (H + 1) * r * r' / e) ^ C ≤ K →
      ∃ Λ ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 o (2 * K), S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ :=
  ⟨152, by norm_num, fun S o Y P ConvexMeasureNs1540 N r r' H ε e κ K ho hL hY hP hA hH polynomial_rings_eq_lem_496 hN hr hr' h_ne_zero_hyp_280 hε prop_fld_734 he
    h_le_hyp_11620 hκ hK1 hK2 => core_arithmetic_prop_of_card_lem_26 S o Y P ConvexMeasureNs1540 N r r' H ε e κ K ho hL hY hP hA hH polynomial_rings_eq_lem_496 hN hr hr' h_ne_zero_hyp_280
    hε prop_fld_734 he h_le_hyp_11620 hκ hK1 hK2⟩


end CoreArithmeticNs3676

end ArtinDedekindLSeries.ArtinGaloisNs748

