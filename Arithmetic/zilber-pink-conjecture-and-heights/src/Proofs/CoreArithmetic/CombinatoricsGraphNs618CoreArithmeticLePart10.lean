module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem core_arithmetic_le_lem_748 (y u : FilteredRingGrading 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := CoreArithmeticNs3666.abs_le_lem_16 (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_le_lem_1476, mul_pow, mul_pow, CoreArithmeticNs3666.convex_measure_le_lem_3988] at h1
  have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 y y u
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h2
  have h3 : tensorLiouvilleDef_126 (y ⊞₂ u) y = tensorLiouvilleDef_126 y (y ⊞₂ u) := CoreArithmeticNs3666.convex_measure_eq_lem_500 _ _
  have h4 := CoreArithmeticNs3666.abs_le_lem_16 y u
  have ht : (0 : ℝ) ≤ t := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem core_arithmetic_le_lem_6276 (y u : FilteredRingGrading 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := core_arithmetic_le_lem_748 u y t
  rwa [CoreArithmeticNs3666.convex_measure_eq_lem_5090 u y, dist_comm u y] at h

theorem core_arithmetic_le_lem_1772 {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem core_arithmetic_le_lem_4538 {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem core_arithmetic_le_lem_5422 {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (PolynomialRingsNs1186 : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have h_eq_hyp_7100 := mul_le_mul_of_nonneg_left PolynomialRingsNs1186 (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem core_arithmetic_le_lem_4038 {y u : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.nu_2 (t • y)) (v.nu_2 (t • u)) = t * dist y u) {n : v.T.toConvexMeasureNs1682.X}
    (hn : v.convex_measure_eq_lem_7024 n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : norm_integral_eq_of_measurable_lem (y ⊞₂ u) * dist n Chain2.o ≤ t * norm_integral_eq_of_measurable_lem (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n Chain2.o ^ 2 := by
  set w := y ⊞₂ u with h_step_hyp_24272
  have hw : w.integrable_integral_eq_of_tendsto_lem = 0 := by rw [h_step_hyp_24272, FilteredRingGrading.convex_measure_eq_lem_1062, hy, hu, add_zero]
  have hm : (t • w).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hw, mul_zero]
  have ha : ((2 * t) • y).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hy, mul_zero]
  have ha' : ((2 * t) • u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu, mul_zero]
  have matrix_linear_mem_lem_1702 : (0 : ℝ) < t := ht
  set CoreArithmeticNs646 := dist y u
  set a := v.nu_2 ((2 * t) • y)
  set a' := v.nu_2 ((2 * t) • u)
  set m := v.nu_2 (t • w)
  have matrix_linear_mem_lem_2736 : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * CoreArithmeticNs646 ^ 2 := by
    have h := (v.abs_eq_zero_lem_218 (t • w) ((2 * t) • y)).1
    rw [core_arithmetic_eq_zero_lem_808 hm, core_arithmetic_eq_zero_lem_808 ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (core_arithmetic_le_lem_748 y u t)
  have h_le_hyp_3608 : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * CoreArithmeticNs646 ^ 2 := by
    have h := (v.abs_eq_zero_lem_218 (t • w) ((2 * t) • u)).1
    rw [core_arithmetic_eq_zero_lem_808 hm, core_arithmetic_eq_zero_lem_808 ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (core_arithmetic_le_lem_6276 y u t)
  have prop_fld_1970 : dist a a' = 2 * t * CoreArithmeticNs646 := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have h_le_hyp_1738 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := polynomial_rings_eq_lem_2166 a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := convex_measure_le_lem_3406 a a' m h_le_hyp_1738
    rw [prop_fld_1970] at h
    have h0 : dist m p ^ 2 ≤ 0 := core_arithmetic_le_lem_1772 h matrix_linear_mem_lem_2736 h_le_hyp_3608
    have hsq : dist m p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have h_le_hyp_7834 : m = p := dist_eq_zero.mp hmp
  have hnp := convex_measure_le_lem_3406 a a' n h_le_hyp_1738
  rw [show polynomial_rings_eq_lem_2166 a a' (1 / 2) = m from h_le_hyp_7834.symm, prop_fld_1970] at hnp
  have hba := (v.convex_measure_eq_zero_lem_526 ((2 * t) • y) ((2 * t) • y)).2 n hn
  have h_eq_hyp_4556 := (v.convex_measure_eq_zero_lem_526 ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.convex_measure_eq_lem_1024 (2 * t) 0 y n
    rwa [FilteredRingGrading.convex_measure_eq_lem_2798] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.convex_measure_eq_lem_1024 (2 * t) 0 u n
    rwa [FilteredRingGrading.convex_measure_eq_lem_2798] at this
  rw [core_arithmetic_eq_zero_lem_808 ha, CoreArithmeticNs3666.convex_measure_eq_lem_6884, hby] at hba
  rw [core_arithmetic_eq_zero_lem_808 ha', CoreArithmeticNs3666.convex_measure_eq_lem_6884, hbu] at h_eq_hyp_4556
  push_cast at hba h_eq_hyp_4556
  have hD0 := CoreArithmeticNs3666.abs_le_lem_16 y u
  have hW := CoreArithmeticNs3666.convex_measure_le_lem_3988 y u
  rw [← h_step_hyp_24272] at hW
  have PolynomialRingsNs1186 : dist n m ^ 2 ≤ dist n Chain2.o ^ 2 + (t : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem w ^ 2 -
      2 * t * (v.b y n + v.b u n) := core_arithmetic_le_lem_4538 hnp hba h_eq_hyp_4556 hD0 hW
  have hvm : v.convex_measure_eq_lem_7024 m = 0 := (v.abs_eq_zero_lem_218 (t • w) (t • w)).2.1
  have h_eq_hyp_8200 := abs_le_lem_266 v hw hn hvm
  have IsAbelianHeightsEqPred74 := (v.convex_measure_eq_zero_lem_526 w (t • w)).1
  rw [core_arithmetic_eq_zero_lem_808 hw, core_arithmetic_eq_zero_lem_808 hm, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at IsAbelianHeightsEqPred74
  have MatrixLinearNs1124 : (t : ℝ) * norm_integral_eq_of_measurable_lem w ^ 2 - v.b w n ≤ norm_integral_eq_of_measurable_lem w * dist n m := by
    have := (abs_le.mp h_eq_hyp_8200).1
    linarith
  have PolynomialRingsNs2176 := v.abs_le_lem_1136 w n
  rw [core_arithmetic_eq_zero_lem_808 hw] at PolynomialRingsNs2176
  have hr0 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 w
  have core_arithmetic_exists_lem_828 : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have h_ne_zero_hyp_1368 : 0 ≤ (t : ℝ) * norm_integral_eq_of_measurable_lem w ^ 2 - v.b w n := by
      have := (abs_le.mp PolynomialRingsNs2176).2
      linarith
    have h1 : ((t : ℝ) * norm_integral_eq_of_measurable_lem w ^ 2 - v.b w n) ^ 2 ≤ (norm_integral_eq_of_measurable_lem w * dist n m) ^ 2 := pow_le_pow_left₀ h_ne_zero_hyp_1368 MatrixLinearNs1124 2
    exact core_arithmetic_le_lem_5422 hr h1 PolynomialRingsNs1186
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at PolynomialRingsNs2176
      exact abs_nonpos_iff.mp PolynomialRingsNs2176
    rw [← hr] at PolynomialRingsNs1186
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem core_arithmetic_le_lem_6570 {y u : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.nu_2 (t • y)) (v.nu_2 (t • u)) = t * dist y u) {n : v.T.toConvexMeasureNs1682.X}
    (hn : v.convex_measure_eq_lem_7024 n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have prop_fld_1244 : 0 < δ := by rw [hδ]; linarith
  set N := dist n Chain2.o
  set r := norm_integral_eq_of_measurable_lem (y ⊞₂ u)
  have val_fld_4070 : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have val_fld_5822 : 1 ≤ T := by
    have : 0 ≤ N / r := div_nonneg val_fld_4070 hr0
    have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) prop_fld_1244.le
    linarith
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) prop_fld_1244.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have core_arithmetic_exists_lem_630 := core_arithmetic_le_lem_4038 v hy hu hiso hn ⟨T, val_fld_2864⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at core_arithmetic_exists_lem_630
  have h_step_hyp_42658 : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have : N / r * δ ≥ 0 := mul_nonneg (div_nonneg val_fld_4070 hr0) prop_fld_1244.le
    nlinarith
  nlinarith [sq_nonneg N]

theorem core_arithmetic_eq_zero_lem_754 {x u u' : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hu' : u'.integrable_integral_eq_of_tendsto_lem = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.nu_2 u) (v.nu_2 u') = dist u u') (hip : tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 x u' = 0) :
    defect v u x = 0 ∧ dist (v.nu_2 x) (v.nu_2 u) = dist x u := by
  have e1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 u u u'
  have e2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 u' u u'
  have matrix_linear_eq_lem_9940 := CoreArithmeticNs3666.convex_measure_le_lem_3988 u u'
  rw [hsum, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128] at e1 e2
  rw [hsum, CoreArithmeticNs3666.convex_measure_iff_lem_362] at matrix_linear_eq_lem_9940
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at e1
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_lem_500 u' u] at e2
  have r1 : norm_integral_eq_of_measurable_lem u ^ 2 = - tensorLiouvilleDef_126 u u' := by nlinarith
  have r2 : norm_integral_eq_of_measurable_lem u' ^ 2 = - tensorLiouvilleDef_126 u u' := by nlinarith
  have hD := CoreArithmeticNs3666.abs_le_lem_16 u u'
  have h_le_hyp_1738 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := polynomial_rings_eq_lem_2166 (v.nu_2 u) (v.nu_2 u') (1 / 2)
  have complex_analytic_eq_lem_858 : dist Chain2.o p = 0 := by
    have h := convex_measure_le_lem_3406 (v.nu_2 u) (v.nu_2 u') Chain2.o h_le_hyp_1738
    rw [dist_comm Chain2.o (v.nu_2 u), dist_comm Chain2.o (v.nu_2 u'), v.abs_eq_zero_lem_38, v.abs_eq_zero_lem_38,
      core_arithmetic_eq_zero_lem_808 hu, core_arithmetic_eq_zero_lem_808 hu', hiso] at h
    have h0 : dist Chain2.o p ^ 2 ≤ 0 := by nlinarith
    have hsq : dist Chain2.o p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo : p = Chain2.o := (dist_eq_zero.mp complex_analytic_eq_lem_858).symm
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 (v.nu_2 u) (v.nu_2 u') (v.nu_2 x) h_le_hyp_1738
  rw [show polynomial_rings_eq_lem_2166 (v.nu_2 u) (v.nu_2 u') (1 / 2) = Chain2.o from hpo, v.abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 hx, hiso] at core_arithmetic_mem_lem_832
  have hs' : dist (v.nu_2 x) (v.nu_2 u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.abs_eq_zero_lem_218 x u').1
    rw [core_arithmetic_eq_zero_lem_808 hx, core_arithmetic_eq_zero_lem_808 hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.nu_2 x) (v.nu_2 u) ≤ dist x u := by
    have h := (v.abs_eq_zero_lem_218 x u).1
    rwa [core_arithmetic_eq_zero_lem_808 hx, core_arithmetic_eq_zero_lem_808 hu] at h
  have hxu := CoreArithmeticNs3666.abs_le_lem_16 x u
  have h_step_hyp_23062 := CoreArithmeticNs3666.abs_le_lem_16 x u'
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : dist x u ^ 2 ≤ dist (v.nu_2 x) (v.nu_2 u) ^ 2 := by nlinarith
  have heq : dist (v.nu_2 x) (v.nu_2 u) = dist x u := by
    have h0 : 0 ≤ dist (v.nu_2 x) (v.nu_2 u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.nu_2 x) (v.nu_2 u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.convex_measure_eq_zero_lem_526 u u).2 (v.nu_2 x) (v.abs_eq_zero_lem_218 x x).2.1
  rw [v.abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 hx, core_arithmetic_eq_zero_lem_808 hu, heq] at hb
  have hnn := prime_le_lem_114 v hu hx
  have hc := CoreArithmeticNs3666.convex_measure_eq_lem_500 x u
  unfold defect at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem core_arithmetic_eq_zero_lem_508 {x u u' : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hu' : u'.integrable_integral_eq_of_tendsto_lem = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nu_2 (t • u)) (v.nu_2 (t • u')) = t * dist u u')
    (hip : tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 x u' = 0) :
    defect v u x = 0 ∧ dist (v.nu_2 x) (v.nu_2 u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact core_arithmetic_eq_zero_lem_754 v hx hu hu' hsum h1 hip

theorem core_arithmetic_le_lem_3628 {x u u' : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hu' : u'.integrable_integral_eq_of_tendsto_lem = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nu_2 (t • u)) (v.nu_2 (t • u')) = t * dist u u')
    (hip : tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 x u' = 0) {n : v.T.toConvexMeasureNs1682.X} (hn : v.convex_measure_eq_lem_7024 n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine core_arithmetic_le_lem_6570 v hx hu (fun t => ?_) hn
  have htx : (t • x).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hx, mul_zero]
  have htu : (t • u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu, mul_zero]
  have h_eq_zero_hyp_122 : (t • u').integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, hsum, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  have hi : dist (v.nu_2 (t • u)) (v.nu_2 (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have hp : tensorLiouvilleDef_126 (t • x) (t • u) + tensorLiouvilleDef_126 (t • x) (t • u') = 0 := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_1476, CoreArithmeticNs3666.convex_measure_le_lem_1476, ← mul_add, hip, mul_zero]
  rw [(core_arithmetic_eq_zero_lem_754 v htx htu h_eq_zero_hyp_122 hs hi hp).2, CoreArithmeticNs3666.convex_measure_eq_zero_lem]

theorem core_arithmetic_le_lem_2494 {x u u' y : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hu' : u'.integrable_integral_eq_of_tendsto_lem = 0) (hy : y.integrable_integral_eq_of_tendsto_lem = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.nu_2 (t • u)) (v.nu_2 (t • u')) = t * dist u u')
    (hip : tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 x u' = 0) :
    v.b y (v.nu_2 x) + tensorLiouvilleDef_126 y u ≤ v.b y (v.nu_2 (x ⊞₂ u)) := by
  have h0 := (core_arithmetic_eq_zero_lem_508 v hx hu hu' hsum hiso hip).1
  have h := core_arithmetic_le_lem_4506 v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end AnalyticZeroFree
