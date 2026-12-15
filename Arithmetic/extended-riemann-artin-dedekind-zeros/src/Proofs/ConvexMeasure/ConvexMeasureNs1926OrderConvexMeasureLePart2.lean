module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1026Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → CoreArithmeticNs2402 M} {d m : ℝ} {φ w η : CurveReduction p M}

theorem convex_measure_le_lem_1266 {s : OnePoint K} {z z' : CoreArithmeticNs2402 M} {ξ : CurveReduction p M}
    (h : dist z z' ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ 2 * (ConvexMeasureNs1422.convex_measure_le_lem_46 s z' ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ)) (η : CurveReduction p M) :
    tensorLiouvilleDef_126 ξ η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s z' η - ConvexMeasureNs1422.convex_measure_le_lem_46 s z η := by
  have e : √(dist z z' ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 - 2 * (ConvexMeasureNs1422.convex_measure_le_lem_46 s z' ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using ConvexMeasureNs1422.convex_measure_le_lem_2010 ξ η s z z'

theorem sum_le_lem_244 (h₀ : norm_integral_eq_of_measurable_lem (submoduleDef p N z₀) = 0) (hη : η.ConvexMeasureNs310) : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z₀ η ≤ 0 := by
  have := CoreArithmeticNs3666.abs_le_lem_606 η (submoduleDef p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(convex_measure_eq_lem_3984 p N z₀).le η hη, le_abs_self (tensorLiouvilleDef_126 η (submoduleDef p N z₀))]

theorem sum_mem_lem_1494 (N : Finset (OnePoint K)) (x y : OnePoint K → CoreArithmeticNs2402 M) (η : CurveReduction p M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs N x η - ConvexMeasureNs1422.PolynomialRingsLemmasNs N y η = ∑ v ∈ N, (ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) η - ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) η) := by
  rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_sub_distrib]
  ring

theorem convex_measure_le_lem_2590 (hw : ConvexMeasureNs1108 N y m w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (z : CoreArithmeticNs2402 M) :
    m ^ 2 - dist (y v) z * m ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v z w := by
  have := ConvexMeasureNs1422.matrix_linear_le_lem_2242 w v (y v) z
  rw [hw.con v core_arithmetic_eq_lem_15176, hw.norm] at this
  linarith

theorem convex_measure_le_lem_1260 (hw : ConvexMeasureNs1108 N y m w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (hn : norm_integral_eq_of_measurable_lem (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : CurveReduction p M) : θ * tensorLiouvilleDef_126 w η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (θ • y v) η := by
  have hc := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_7098 _ _ ⟨θ.coe_nonneg, hθ⟩, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, CoreArithmeticNs3666.convex_measure_eq_lem_2438,
    Real.toNNReal_coe, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, hw.con v core_arithmetic_eq_lem_15176, mul_zero, zero_add] at hc
  have := convex_measure_le_lem_1266 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (CoreArithmeticNs3666.convex_measure_eq_lem_6884 θ (y v)).trans (by rw [hn]),
      CoreArithmeticNs3666.convex_measure_eq_lem_6884, hw.norm,
      ConvexMeasureNs1422.convex_measure_lt_lem_58, ConvexMeasureNs1422.convex_measure_lt_lem_58, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [CoreArithmeticNs3666.convex_measure_eq_lem_1146, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, sub_zero] at this

structure ConvexMeasureOrderNs (N : Finset (OnePoint K)) (z₀ x : OnePoint K → CoreArithmeticNs2402 M) (d : ℝ) (φ : CurveReduction p M) :
    Prop where
  mvpoly_poly_eq_lem_416 : norm_integral_eq_of_measurable_lem (submoduleDef p N z₀) = 0
  log_eventually_lem_8 : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.ConvexMeasureNs310
  norm : norm_integral_eq_of_measurable_lem φ = d
  deg : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z₀ φ = 0
  slope : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) φ - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) φ = d ^ 2

theorem tot_deg_ne_zero_of_mvpoly_poly_lem (hN : 0 < N.card) (h₀ : norm_integral_eq_of_measurable_lem (submoduleDef p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : norm_integral_eq_of_measurable_lem (submoduleDef p N x) = N.card * d) :
    ∃ φ : CurveReduction p M, ConvexMeasureOrderNs N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := convex_measure_eq_lem_3984 p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • submoduleDef p N x with hφ
  have hn : norm_integral_eq_of_measurable_lem φ = d := by rw [hφ, CoreArithmeticNs3666.convex_measure_eq_lem_6884, hS]; push_cast; field_simp
  have hx : ConvexMeasureNs1422.PolynomialRingsLemmasNs N x φ = N.card * d ^ 2 := by
    rw [hφ, ConvexMeasureNs1422.sum_mem_lem_910, H.eq, hS]; push_cast; field_simp
  have hle : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) φ - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) φ ≤ d ^ 2 := fun v core_arithmetic_eq_lem_15176 => by
    have := ConvexMeasureNs1422.matrix_linear_le_lem_2242 φ v (x v) (z₀ v)
    rwa [dist_comm, hd v core_arithmetic_eq_lem_15176, hn, ← sq] at this
  have e := sum_mem_lem_1494 N x z₀ φ
  have h0 := sum_le_lem_244 h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (Finset.sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

namespace ConvexMeasureOrderNs
variable (h : ConvexMeasureOrderNs N z₀ x d φ)
include h

theorem convex_measure_eq_lem_4730 {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (η : CurveReduction p M) :
    tensorLiouvilleDef_126 φ η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) η - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) η :=
  convex_measure_le_lem_1266 (by rw [h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176, h.norm, h.slope v core_arithmetic_eq_lem_15176]; linarith) η

private theorem card_eq_lem_322 {z : OnePoint K → CoreArithmeticNs2402 M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) φ - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) φ) : submoduleDef p N z = (N.card * θ) • φ := by
  have H := convex_measure_eq_lem_3984 p N z
  have hn := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (submoduleDef p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => (ConvexMeasureNs1422.matrix_linear_le_lem_2242 (submoduleDef p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v core_arithmetic_eq_lem_15176).1 hn)
  have s2 := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have ha : norm_integral_eq_of_measurable_lem (submoduleDef p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 φ), sum_mem_lem_1494 N z z₀ (submoduleDef p N z),
      sum_le_lem_244 h.mvpoly_poly_eq_lem_416 H.fin]
  refine (H.abs_le_lem_12 (h.fin.smul _) ?_).symm
  rw [ConvexMeasureNs1422.sum_mem_lem_910, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z φ by
    linarith [h.deg, sum_mem_lem_1494 N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

theorem card_mem_lem_16 {θ : ℝ≥0} (hθ : θ ≤ 1) :
    submoduleDef p N (fun v => polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.card_eq_lem_322 fun v core_arithmetic_eq_lem_15176 => ⟨?_, ?_⟩
  · have := convex_measure_le_lem_3406 (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 φ)) two_ne_zero).1 (by linarith)
  · have := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) φ - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v core_arithmetic_eq_lem_15176]
    simp only at this
    linarith

theorem convex_measure_le_of_card_lem_4 (hN : 0 < N.card) (hw : ConvexMeasureNs1108 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * tensorLiouvilleDef_126 w φ + θ * d ^ 2 := by
  have H := (convex_measure_eq_lem_3984 p N fun v => polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ).le w hw.fin
  rw [h.card_mem_lem_16 hθ, CoreArithmeticNs3666.convex_measure_eq_lem_5064, ConvexMeasureNs1422.PolynomialRingsLemmasNs, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * ConvexMeasureNs1422.convex_measure_le_lem_46 v (polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ) w := fun v core_arithmetic_eq_lem_15176 => by
    have h1 := convex_measure_le_lem_3406 (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v core_arithmetic_eq_lem_15176, hr v core_arithmetic_eq_lem_15176, h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176] at h1
    nlinarith [convex_measure_le_lem_2590 hw core_arithmetic_eq_lem_15176 (polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ))]
  have := Finset.sum_le_sum s
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem finrank_zmod_le_lem_2 (hN : 0 < N.card) (hw : ConvexMeasureNs1108 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * tensorLiouvilleDef_126 w φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.convex_measure_le_of_card_lem_4 hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end ConvexMeasureOrderNs

theorem convex_measure_le_lem_3718 {a b : OnePoint K} (hab : a ≠ b) (u u' : CoreArithmeticNs2402 M) (hη : η.ConvexMeasureNs310)
    (c : OnePoint K) : ConvexMeasureNs1422.convex_measure_le_lem_46 a u η + ConvexMeasureNs1422.convex_measure_le_lem_46 b u' η - η.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 (η.convex_measure_eq_lem_120 c) (u ⊞₂ u') := by
  have := ConvexMeasureNs1422.convex_measure_le_lem_186 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (u ⊞₂ u')) c
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472] at this
  linarith [convex_measure_le_lem_668 p hab u u' hη]

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : ConvexMeasureOrderNs N (fun v => β • y v) x d φ) (hw : ConvexMeasureNs1108 N y m w)
  (hy : ∀ v ∈ N, norm_integral_eq_of_measurable_lem (y v) = m) (hx : ∀ v ∈ N, norm_integral_eq_of_measurable_lem (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, tensorLiouvilleDef_126 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem abs_eq_lem_550 {v} (core_arithmetic_eq_lem_15176 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := CoreArithmeticNs3666.abs_eq_fld 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v core_arithmetic_eq_lem_15176)

include h hy hx ht
private theorem ConvexMeasureOrderNs.card_abs_le_lem_22 {v} (core_arithmetic_eq_lem_15176 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := CoreArithmeticNs3666.abs_le_lem_16 (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_1146, hy v core_arithmetic_eq_lem_15176,
    hx v core_arithmetic_eq_lem_15176, ht v core_arithmetic_eq_lem_15176] at this
  linarith

include hw
private theorem ConvexMeasureOrderNs.abs_le_of_card_lem {v} (core_arithmetic_eq_lem_15176 : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * tensorLiouvilleDef_126 w φ := by
  have := h.finrank_zmod_le_lem_2 (Finset.card_pos.2 ⟨v, core_arithmetic_eq_lem_15176⟩) hw hs hk (fun _ => he ▸ abs_eq_lem_550 hy)
    fun u hu => by rw [CoreArithmeticNs3666.abs_le_lem_16, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.card_abs_le_lem_22 hy hx ht core_arithmetic_eq_lem_15176]

theorem ConvexMeasureOrderNs.sum_le_lem_4 (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ tensorLiouvilleDef_126 (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.abs_le_of_card_lem hw hy hx ht ha (by linarith) (by linarith) e
  have hca := convex_measure_le_lem_2590 hw ha (β • y a)
  rw [abs_eq_lem_550 hy ha, e] at hca
  have h3 := convex_measure_le_lem_3718 hab (x a) (y b) hw.fin c
  rw [hw.convex_measure_eq_lem_120 hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.convex_measure_eq_lem_4730 ha w, CoreArithmeticNs3666.convex_measure_eq_lem_500 φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * tensorLiouvilleDef_126 w φ)
      (sub_pos.2 hβ')]

theorem ConvexMeasureOrderNs.IsAbsPropPred (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ tensorLiouvilleDef_126 (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.abs_le_of_card_lem hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : tensorLiouvilleDef_126 w w = m ^ 2 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, hw.norm]
  have hs := convex_measure_le_lem_1260 hw ha (hy a ha) hβ.le w
  have hf := ConvexMeasureNs1422.convex_measure_le_lem_3826 w a (x a)
  rw [hww] at hs
  rw [hw.convex_measure_eq_lem_120 ha (hy a ha), CoreArithmeticNs3666.convex_measure_eq_lem_500, ht a ha] at hf
  have hφw : tensorLiouvilleDef_126 φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.convex_measure_eq_lem_4730 ha w])
    (by rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : norm_integral_eq_of_measurable_lem (φ ⊞₂ β • w) ^ 2 = f := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h.norm, hw.norm, CoreArithmeticNs3666.convex_measure_eq_lem_5064, hφw,
      h.card_abs_le_lem_22 hy hx ht ha]
    ring
  have h_mem_hyp_2026 := CoreArithmeticNs3666.convex_measure_le_lem_3684 w φ (β • w)
  have h_eq_hyp_7672 := CoreArithmeticNs3666.convex_measure_le_lem_3684 φ φ (β • w)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, hww] at h_mem_hyp_2026
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, h.norm, hφw, h.card_abs_le_lem_22 hy hx ht ha] at h_eq_hyp_7672
  have h_le_hyp_10352 : t ≤ tensorLiouvilleDef_126 w (φ ⊞₂ β • w) := by linarith [CoreArithmeticNs3666.convex_measure_eq_lem_500 φ w]
  have hcon : ∀ v ∈ N, f ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) (φ ⊞₂ β • w) := fun v core_arithmetic_eq_lem_15176 => by
    linarith [h.convex_measure_eq_lem_4730 core_arithmetic_eq_lem_15176 (φ ⊞₂ β • w), convex_measure_le_lem_1260 hw core_arithmetic_eq_lem_15176 (hy v core_arithmetic_eq_lem_15176) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left h_le_hyp_10352 β.coe_nonneg]
  have h_step_hyp_26934 : ∀ v ∈ N, (φ ⊞₂ β • w).convex_measure_eq_lem_120 v = x v := fun v core_arithmetic_eq_lem_15176 => by
    have h1 := ConvexMeasureNs1422.convex_measure_le_lem_3826 (φ ⊞₂ β • w) v (x v)
    have h2 := CoreArithmeticNs3666.abs_le_lem_16 ((φ ⊞₂ β • w).convex_measure_eq_lem_120 v) (x v)
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080, hx v core_arithmetic_eq_lem_15176, hΦ, CoreArithmeticNs3666.convex_measure_eq_lem_500] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v core_arithmetic_eq_lem_15176]) (sq_nonneg _)))
  have s1 : ∑ v ∈ N, (β : ℝ) * m ^ 2 ≤ ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (β • y v) w :=
    Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => hww ▸ convex_measure_le_lem_1260 hw core_arithmetic_eq_lem_15176 (hy v core_arithmetic_eq_lem_15176) hβ.le w
  have s2 : ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => by
      have := ConvexMeasureNs1422.convex_measure_le_lem_3826 (φ ⊞₂ β • w) v (x v)
      rw [h_step_hyp_26934 v core_arithmetic_eq_lem_15176, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, hx v core_arithmetic_eq_lem_15176] at this
      linarith [h.convex_measure_eq_lem_4730 core_arithmetic_eq_lem_15176 (φ ⊞₂ β • w)]
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have hD := ConvexMeasureNs1422.convex_measure_le_lem_2942 N (fun v => β • y v) h.fin (hw.fin.smul β)
  rw [ConvexMeasureNs1422.sum_mem_lem_910, h.deg] at hD
  simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs, hw.dg] at hD
  have h3 := convex_measure_le_lem_3718 hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := convex_measure_le_lem_1260 hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [h_step_hyp_26934 c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have h_le_hyp_2874 : 0 ≤ ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg h_le_hyp_2874, congrArg (· * t) hk]

end Order

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
