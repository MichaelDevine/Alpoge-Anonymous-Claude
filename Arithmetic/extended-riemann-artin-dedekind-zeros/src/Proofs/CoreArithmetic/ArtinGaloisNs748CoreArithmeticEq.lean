module

public import Proofs.CoreArithmetic.ArtinGaloisNs748ComputableExistsPred12

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open scoped NNReal

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]

namespace CoreArithmeticNs3676

variable (S : CoreArithmeticNs3676 𝔏 X) {ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)} {Y : Finset (FilteredRingGrading 𝔏)} {P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem core_arithmetic_eq_lem_4822 {y z : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) (hz : IsCardLePred12 z) : IsCardLePred12 (y ⊞₂ z) := by
  unfold IsCardLePred12 at *
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy, hz, add_zero]

theorem core_arithmetic_eq_lem_21408 : IsCardLePred12 (0 : FilteredRingGrading 𝔏) := by
  unfold IsCardLePred12
  have h : (0 : FilteredRingGrading 𝔏) = (0 : ℝ≥0) • (0 : FilteredRingGrading 𝔏) := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _).symm
  rw [h, FilteredRingGrading.integral_le_lem_12, NNReal.coe_zero, zero_mul]

theorem core_arithmetic_eq_lem_8432 (y : FilteredRingGrading 𝔏) : dist 0 y = norm_integral_eq_of_measurable_lem y := by
  have h := CoreArithmeticNs3666.convex_measure_le_lem_3588 (0 : FilteredRingGrading 𝔏) y
  rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2438] at h

theorem artin_galois_le_lem_1096 (y z : FilteredRingGrading 𝔏) : norm_integral_eq_of_measurable_lem (y ⊞₂ z) ≤ norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z := by
  calc norm_integral_eq_of_measurable_lem (y ⊞₂ z) = dist 0 (y ⊞₂ z) := (core_arithmetic_eq_lem_8432 _).symm
    _ ≤ dist 0 y + dist y (y ⊞₂ z) := dist_triangle _ _ _
    _ = norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z := by rw [core_arithmetic_eq_lem_8432, CoreArithmeticNs3666.convex_measure_le_lem_3588]

theorem abs_le_lem_290 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) :
    |S.b y m - S.b y m'| ≤ norm_integral_eq_of_measurable_lem y * dist m m' := by
  have h := S.core_arithmetic_le_lem_1526 m hm m' hm' y 0 hy core_arithmetic_eq_lem_21408
  rwa [S.mvpoly_poly_eq_lem_1076 m hm, S.mvpoly_poly_eq_lem_1076 m' hm', sub_zero, sub_zero, dist_comm,
    core_arithmetic_eq_lem_8432] at h

theorem core_arithmetic_mem_lem_638 {z : FilteredRingGrading 𝔏} (hz : z ∈ ConvexMeasureNs1540) : S.R Λ z ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2 :=
  Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)

theorem core_arithmetic_mem_lem_760 {w z : FilteredRingGrading 𝔏} (hw : w ∈ ConvexMeasureNs1540) (hz : z ∈ ConvexMeasureNs1540) :
    S.R (S.R Λ w) z ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2 :=
  Or.inr ⟨S.R Λ w, Or.inr ⟨Λ, Set.mem_singleton Λ, w, hw, rfl⟩, z, hz, rfl⟩

theorem CoreArithmeticNs50.core_arithmetic_le_lem_2214 (hΛ : Λ ∈ S.ComplexAnalyticNs18) (hst : S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) (hL : IsComputableExistsPred12 Y P r)
    (combinatoricsGraphDef_90 : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {A : ℝ≥0} {y u w : FilteredRingGrading 𝔏} (hp : (y, A • u) ∈ P)
    (h_eq_hyp_822 : A • w ∈ ConvexMeasureNs1540) :
    dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
  have h_mem_hyp_626 : A • u ∈ Y := (hL.2 _ hp).2.1
  have h_step_hyp_42896 : IsCardLePred12 (A • u) := (hL.1 _ h_mem_hyp_626).1
  obtain ⟨h_step_hyp_30992, h_step_hyp_3474, -, hip⟩ := combinatoricsGraphDef_90 _ h_eq_hyp_822
  have h1 : S.wittSubspaceDef_534 Λ (A • u) (S.R Λ (A • w)) ≤ e := hst.abelian_heights_le_lem_226 _ (S.core_arithmetic_mem_lem_638 h_eq_hyp_822) _ h_mem_hyp_626
  have h2 := hip _ h_mem_hyp_626
  have h3 := neg_abs_le (tensorLiouvilleDef_126 (A • u) (A • w))
  have hd : S.defect Λ (A • u) (A • w) ≤ e + κ := by
    unfold defect
    linarith
  have h4 := S.core_arithmetic_le_lem_6126 hΛ h_step_hyp_42896 h_step_hyp_30992 h_step_hyp_3474
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem CoreArithmeticNs50.abs_eq_lem_14 (hΛ : Λ ∈ S.ComplexAnalyticNs18) (hst : S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) (hL : IsComputableExistsPred12 Y P r)
    (combinatoricsGraphDef_90 : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {y z : FilteredRingGrading 𝔏} (hy : y ∈ Y) (hz : IsCardLePred12 z) (hzb : IsCoreArithmeticExistsPred342 z)
    {t : ℝ≥0} (ht : 0 < t) (h_step_hyp_18114 : t • z ∈ ConvexMeasureNs1540) {m : X} (hm : m ∈ S.Z) :
    S.wittSubspaceDef_534 Λ y m + S.wittSubspaceDef_534 Λ z m - dist Λ m ^ 2 / (2 * t) - (e + κ) ≤ S.wittSubspaceDef_534 Λ (y ⊞₂ z) m := by
  have hyc : IsCardLePred12 y := (hL.1 y hy).1
  obtain ⟨-, -, -, hip⟩ := combinatoricsGraphDef_90 _ h_step_hyp_18114
  have h := S.core_arithmetic_le_lem_626 hΛ hyc hz hzb hm ht
  have hg : S.wittSubspaceDef_534 Λ y (S.R Λ (t • z)) ≤ e := hst.abelian_heights_le_lem_226 _ (S.core_arithmetic_mem_lem_638 h_step_hyp_18114) y hy
  have hi := neg_abs_le (tensorLiouvilleDef_126 y (t • z))
  have norm_le_lem_352 := hip y hy
  have h_step_hyp_50860 : S.defect Λ y (t • z) ≤ e + κ := by
    unfold defect
    linarith
  linarith

theorem CoreArithmeticNs50.coreArithmeticDef_1080 (hΛ : Λ ∈ S.ComplexAnalyticNs18) (hst : S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) (hL : IsComputableExistsPred12 Y P r)
    (combinatoricsGraphDef_90 : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {A : ℝ≥0} {y u w : FilteredRingGrading 𝔏} (hp : (y, A • u) ∈ P) (hu : IsCardLePred12 u)
    (hw : IsCardLePred12 w) (h_eq_hyp_822 : A • w ∈ ConvexMeasureNs1540) (hκ : 0 ≤ κ) :
    |S.wittSubspaceDef_534 Λ y (S.R Λ (A • (u ⊞₂ w))) - S.wittSubspaceDef_534 Λ y (S.R Λ (A • u))| ≤
      r * √(2 * (e + κ)) + ε := by
  have h_eq_hyp_3080 : y ∈ Y := (hL.2 _ hp).1
  have h_mem_hyp_626 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨hyc, hyr⟩ := hL.1 _ h_eq_hyp_3080
  have h_step_hyp_42896 : IsCardLePred12 (A • u) := (hL.1 _ h_mem_hyp_626).1
  obtain ⟨h_step_hyp_30992, ⟨a, ha⟩, -, -⟩ := combinatoricsGraphDef_90 _ h_eq_hyp_822
  have hμ : S.R Λ (A • w) ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 Λ hΛ _ h_step_hyp_30992 a ha
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.prop_fld_256 Λ hΛ _ (core_arithmetic_le_lem_5044 (core_arithmetic_eq_lem_4822 hu hw) A)
  have h_ne_zero_hyp_122 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.prop_fld_256 _ hμ _ h_step_hyp_42896
  have hd := hst.core_arithmetic_le_lem_2214 S hΛ hL combinatoricsGraphDef_90 hp h_eq_hyp_822
  have hlip := S.abs_le_lem_290 hn h_ne_zero_hyp_122 hyc
  have hr : 0 ≤ r := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans hyr
  have hm : norm_integral_eq_of_measurable_lem y * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      r * √(2 * (e + κ)) := mul_le_mul hyr hd dist_nonneg hr
  have hS2 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.abs_mem_fld _ (S.core_arithmetic_mem_lem_638 h_eq_hyp_822) _ hp
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp hS2
  unfold wittSubspaceDef_534
  rw [abs_le]
  constructor <;> linarith

theorem CoreArithmeticNs50.core_arithmetic_prop_lem_12 (hΛ : Λ ∈ S.ComplexAnalyticNs18) (hst : S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) (hL : IsComputableExistsPred12 Y P r)
    (combinatoricsGraphDef_90 : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {A : ℝ≥0} {ρ : ℝ} {y u z w : FilteredRingGrading 𝔏} (hp : (y, A • u) ∈ P)
    (hu : IsCardLePred12 u) (hz : IsCardLePred12 z) (hzb : IsCoreArithmeticExistsPred342 z) (hzρ : norm_integral_eq_of_measurable_lem z ≤ ρ) (hw : IsCardLePred12 w)
    (h_norm_lt_hyp_30 : norm_integral_eq_of_measurable_lem w ≤ ρ) (h_eq_hyp_822 : A • w ∈ ConvexMeasureNs1540) {t : ℝ≥0} (ht : 0 < t) (h_step_hyp_18114 : t • z ∈ ConvexMeasureNs1540)
    (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    S.wittSubspaceDef_534 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.wittSubspaceDef_534 Λ y (S.R Λ (A • u)) + S.wittSubspaceDef_534 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        ((A * ρ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
          (r + 2 * ρ) * √(2 * (e + κ))) := by
  have h_eq_hyp_3080 : y ∈ Y := (hL.2 _ hp).1
  have h_mem_hyp_626 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨a', ha'⟩ : IsCoreArithmeticExistsPred342 (A • u) := (hL.2 _ hp).2.2
  obtain ⟨hyc, hyr⟩ := hL.1 _ h_eq_hyp_3080
  obtain ⟨h_step_hyp_42896, h_step_hyp_30818⟩ := hL.1 _ h_mem_hyp_626
  obtain ⟨h_step_hyp_30992, ⟨a, ha⟩, -, h_step_hyp_4470⟩ := combinatoricsGraphDef_90 _ h_eq_hyp_822
  obtain ⟨h_step_hyp_6510, ⟨c, hc⟩, h_step_hyp_48426, h_step_hyp_42334⟩ := combinatoricsGraphDef_90 _ h_step_hyp_18114
  have hμ : S.R Λ (A • w) ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 Λ hΛ _ h_step_hyp_30992 a ha
  have h_eq_hyp_8132 : S.R (S.R Λ (A • w)) (A • u) ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 _ hμ _ h_step_hyp_42896 a' ha'
  have hμ₂ : S.R (S.R Λ (A • w)) (t • z) ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 _ hμ _ h_step_hyp_6510 c hc
  have h_mem_hyp_3806 : Λ ∈ S.Z := S.val_fld_1920 hΛ
  have h_step_hyp_738 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.val_fld_1920 h_eq_hyp_8132
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.prop_fld_256 Λ hΛ _ (core_arithmetic_le_lem_5044 (core_arithmetic_eq_lem_4822 hu hw) A)
  have hq₁ : S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u) ∈ S.Z := S.prop_fld_256 _ hμ₂ _ h_step_hyp_42896
  have hq₂ : S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z) ∈ S.Z := S.prop_fld_256 _ h_eq_hyp_8132 _ h_step_hyp_6510
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hst.abs_mem_fld _ (S.core_arithmetic_mem_lem_638 h_eq_hyp_822) _ hp)
  have hr : 0 ≤ r := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans hyr
  have hr' : 0 ≤ r' := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans h_step_hyp_48426
  have hρ : 0 ≤ ρ := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans hzρ
  have h1 := S.core_arithmetic_le_lem_626 h_eq_hyp_8132 hyc hz hzb h_mem_hyp_3806 ht
  have h2 : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ≤ A * ρ + r := by
    calc dist (S.R (S.R Λ (A • w)) (A • u)) Λ
        ≤ dist (S.R (S.R Λ (A • w)) (A • u)) (S.R Λ (A • w)) + dist (S.R Λ (A • w)) Λ :=
          dist_triangle _ _ _
      _ = norm_integral_eq_of_measurable_lem (A • u) + A * norm_integral_eq_of_measurable_lem w := by
          rw [S.prop_fld_974 _ hμ _ h_step_hyp_42896, S.prop_fld_974 Λ hΛ _ h_step_hyp_30992, CoreArithmeticNs3666.convex_measure_eq_lem_6884 A w]
      _ ≤ r + A * ρ := add_le_add h_step_hyp_30818 (mul_le_mul_of_nonneg_left h_norm_lt_hyp_30 A.2)
      _ = A * ρ + r := add_comm _ _
  have h2' : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ^ 2 / (2 * t) ≤ (A * ρ + r) ^ 2 / (2 * t) := by
    gcongr
  have h_le_hyp_4682 : S.wittSubspaceDef_534 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e + κ := by
    have g1 : S.wittSubspaceDef_534 Λ (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e :=
      hst.abelian_heights_le_lem_226 _ (S.core_arithmetic_mem_lem_760 h_eq_hyp_822 h_step_hyp_18114) _ h_mem_hyp_626
    have g2 := S.prop_fld_608 Λ hΛ (A • u) (A • w) h_step_hyp_42896 h_step_hyp_30992
    have coreArithmeticDef_2204 := h_step_hyp_4470 _ h_mem_hyp_626
    have artin_galois_eq_lem_10278 := neg_abs_le (tensorLiouvilleDef_126 (A • u) (A • w))
    unfold wittSubspaceDef_534 at g1 ⊢
    linarith
  have h_step_hyp_14074 := S.core_arithmetic_le_of_abs_lem_14 hμ h_step_hyp_42896 h_step_hyp_6510 ⟨a', ha'⟩ ⟨c, hc⟩ (κ := κ) (e := e + κ)
    (ρ := r' + 1) (h_step_hyp_42334 _ h_mem_hyp_626) h_le_hyp_4682 (by linarith) (by linarith) (by linarith)
  rw [show e + κ + κ = e + 2 * κ by ring] at h_step_hyp_14074
  have h_step_hyp_50860 : S.defect (S.R (S.R Λ (A • w)) (A • u)) y (t • z) ≤
      2 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ := by
    have l1 := abs_le.mp (S.abs_le_lem_290 hq₂ hq₁ hyc)
    have sqrtNormIntegralDef : norm_integral_eq_of_measurable_lem y * dist (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
        (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) ≤
        5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by
      rw [dist_comm]
      calc norm_integral_eq_of_measurable_lem y * dist (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u))
            (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
          ≤ r * (5 * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ)) := mul_le_mul hyr h_step_hyp_14074 dist_nonneg hr
        _ = 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by ring
    have core_arithmetic_le_lem_1308 : |S.b y (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.abs_mem_fld _ (S.core_arithmetic_mem_lem_760 h_eq_hyp_822 h_step_hyp_18114) _ hp
    have core_arithmetic_le_lem_2090 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.abs_mem_fld _ (S.core_arithmetic_mem_lem_638 h_eq_hyp_822) _ hp
    have core_arithmetic_le_lem_6338 := neg_abs_le (tensorLiouvilleDef_126 y (t • z))
    have core_arithmetic_le_lem_4034 := h_step_hyp_42334 _ h_eq_hyp_3080
    have h_step_hyp_9928 := abs_le.mp core_arithmetic_le_lem_1308
    have h_eq_hyp_5984 := abs_le.mp core_arithmetic_le_lem_2090
    unfold defect wittSubspaceDef_534
    linarith
  have hd := hst.core_arithmetic_le_lem_2214 S hΛ hL combinatoricsGraphDef_90 hp h_eq_hyp_822
  have m1 := abs_le.mp (S.abs_le_lem_290 hn h_step_hyp_738 (core_arithmetic_eq_lem_4822 hyc hz))
  have log_sum_prod_exists_lem := abs_le.mp (S.abs_le_lem_290 hn h_step_hyp_738 hz)
  have abelian_heights_eq_lem_2914 : norm_integral_eq_of_measurable_lem (y ⊞₂ z) * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      (r + ρ) * √(2 * (e + κ)) :=
    mul_le_mul ((artin_galois_le_lem_1096 y z).trans (add_le_add hyr hzρ)) hd dist_nonneg (by linarith)
  have val_fld_1812 : norm_integral_eq_of_measurable_lem z * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      ρ * √(2 * (e + κ)) := mul_le_mul hzρ hd dist_nonneg hρ
  have val_fld_5106 : (r + ρ) * √(2 * (e + κ)) + ρ * √(2 * (e + κ)) = (r + 2 * ρ) * √(2 * (e + κ)) := by
    ring
  have core_arithmetic_le_lem_2090 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.abs_mem_fld _ (S.core_arithmetic_mem_lem_638 h_eq_hyp_822) _ hp
  have h_eq_hyp_5984 := abs_le.mp core_arithmetic_le_lem_2090
  unfold wittSubspaceDef_534 at h1 ⊢
  linarith

end CoreArithmeticNs3676

end ArtinDedekindLSeries.ArtinGaloisNs748
