module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1026

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → CoreArithmeticNs2402 M} {d m : ℝ} {φ w η : CurveReduction p M}

theorem convex_measure_le_lem_1266 {s : OnePoint K} {z z' : CoreArithmeticNs2402 M} {ξ : CurveReduction p M}
    (h : dist z z' ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ 2 * (ConvexMeasureNs1422.convex_measure_le_lem_46 s z' ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ)) (η : CurveReduction p M) :
    tensorLiouvilleDef_126 ξ η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s z' η - ConvexMeasureNs1422.convex_measure_le_lem_46 s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using ConvexMeasureNs1422.convex_measure_le_lem_2010 ξ η s z z'

theorem sum_le_lem_244 (h₀ : norm_integral_eq_of_measurable_lem (submoduleDef p N z₀) = 0) (hη : η.ConvexMeasureNs310) : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z₀ η ≤ 0 := by
  simpa [convex_measure_iff_lem_82.1 h₀] using (convex_measure_eq_lem_3984 p N z₀).le η hη

theorem sum_mem_lem_1494 (N : Finset (OnePoint K)) (x y : OnePoint K → CoreArithmeticNs2402 M) (η : CurveReduction p M) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs N x η - ConvexMeasureNs1422.PolynomialRingsLemmasNs N y η = ∑ v ∈ N, (ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) η - ConvexMeasureNs1422.convex_measure_le_lem_46 v (y v) η) := by
  rw [Finset.sum_sub_distrib, ConvexMeasureNs1422.PolynomialRingsLemmasNs, ConvexMeasureNs1422.PolynomialRingsLemmasNs]
  ring

theorem convex_measure_le_lem_2590 (hw : ConvexMeasureNs1108 N y m w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (z : CoreArithmeticNs2402 M) :
    m ^ 2 - dist (y v) z * m ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v z w := by
  have := ConvexMeasureNs1422.matrix_linear_le_lem_2242 w v (y v) z
  rw [hw.con v core_arithmetic_eq_lem_15176, hw.norm] at this
  linarith
theorem convex_measure_le_lem_1260 (hw : ConvexMeasureNs1108 N y m w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (hn : norm_integral_eq_of_measurable_lem (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : CurveReduction p M) : θ * tensorLiouvilleDef_126 w η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (θ • y v) η := by
  have h_step_hyp_27092 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := abs_eq_fld 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← norm_integral_eq_of_measurable_lem, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ convex_measure_le_lem_2590 hw core_arithmetic_eq_lem_15176 (θ • y v)) θ.coe_nonneg
  have h₂ := convex_measure_le_lem_1266 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← norm_integral_eq_of_measurable_lem, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, hn, hw.norm, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, ConvexMeasureNs1422.convex_measure_lt_lem_58]
    nlinarith) η
  rwa [convex_measure_eq_lem_1146, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, sub_zero] at h₂

structure ConvexMeasureOrderNs (N : Finset (OnePoint K)) (z₀ x : OnePoint K → CoreArithmeticNs2402 M) (d : ℝ) (φ : CurveReduction p M) : Prop where
  mvpoly_poly_eq_lem_416 : norm_integral_eq_of_measurable_lem (submoduleDef p N z₀) = 0
  log_eventually_lem_8 : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.ConvexMeasureNs310
  norm : norm_integral_eq_of_measurable_lem φ = d
  deg : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z₀ φ = 0
  slope : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) φ - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) φ = d ^ 2

theorem tot_deg_ne_zero_of_mvpoly_poly_lem (hN : 0 < N.card) (h₀ : norm_integral_eq_of_measurable_lem (submoduleDef p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : norm_integral_eq_of_measurable_lem (submoduleDef p N x) = N.card * d) : ∃ φ : CurveReduction p M, ConvexMeasureOrderNs N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := convex_measure_eq_lem_3984 p N x
  set φ := (N.card : ℝ≥0)⁻¹ • submoduleDef p N x with hφ
  have fin : φ.ConvexMeasureNs310 := H.fin.smul _
  have norm : norm_integral_eq_of_measurable_lem φ = d := by
    rw [hφ, convex_measure_eq_lem_6884, hS]
    push_cast
    field_simp
  have top : ConvexMeasureNs1422.PolynomialRingsLemmasNs N x φ = N.card * d ^ 2 := by
    rw [hφ, ConvexMeasureNs1422.sum_mem_lem_910, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) φ - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) φ ≤ d ^ 2 := fun v core_arithmetic_eq_lem_15176 => by
    simpa only [dist_comm (x v), hd v core_arithmetic_eq_lem_15176, norm, ← pow_two] using ConvexMeasureNs1422.matrix_linear_le_lem_2242 φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := sum_le_lem_244 h₀ fin
  have diff := sum_mem_lem_1494 N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace ConvexMeasureOrderNs
variable (h : ConvexMeasureOrderNs N z₀ x d φ)
include h

theorem convex_measure_eq_lem_4730 {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (η : CurveReduction p M) : tensorLiouvilleDef_126 φ η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) η - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) η :=
  convex_measure_le_lem_1266 (by rw [h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176, h.norm, h.slope v core_arithmetic_eq_lem_15176, two_mul]) η

theorem card_mem_lem_16 {θ : ℝ≥0} (hθ : θ ≤ 1) : submoduleDef p N (fun v => polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := convex_measure_eq_lem_3984 p N fun v => polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ
  have norm := H.integral_le_lem (convex_measure_eq_lem_3984 p N z₀)
  rw [convex_measure_iff_lem_82.1 h.mvpoly_poly_eq_lem_416, ← norm_integral_eq_of_measurable_lem, Finset.sum_congr rfl (g := fun _ => θ * d) fun v core_arithmetic_eq_lem_15176 => by
    rw [dist_comm, convex_measure_mem_lem_296 _ _ mem, h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := sum_mem_lem_1494 N (fun v => polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ) z₀ φ
  have IsCardSumLePred6 := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => ConvexMeasureNs1422.convex_measure_le_lem_46 v (polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ) φ - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z₀ v) φ) fun v core_arithmetic_eq_lem_15176 => by
      have := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 φ v (z₀ v) (x v) θ mem
      rw [← h.slope v core_arithmetic_eq_lem_15176]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at IsCardSumLePred6
  refine (H.abs_le_lem_12 (h.fin.smul _) ?_).symm
  rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_6884, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left IsCardSumLePred6 (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) norm 2
  nlinarith

theorem convex_measure_le_of_card_lem_4 (hN : 0 < N.card) (hw : ConvexMeasureNs1108 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * tensorLiouvilleDef_126 w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (convex_measure_eq_lem_3984 p N fun v => polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ).le w hw.fin
  rw [h.card_mem_lem_16 hθ, convex_measure_eq_lem_5064, ConvexMeasureNs1422.PolynomialRingsLemmasNs, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * ConvexMeasureNs1422.convex_measure_le_lem_46 v (polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ) w) fun v core_arithmetic_eq_lem_15176 => by
      have h₁ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_2590 hw core_arithmetic_eq_lem_15176 (polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ)) hα.le
      have h₂ := convex_measure_le_lem_3406 (z₀ v) (x v) (y v) mem
      rw [hy v core_arithmetic_eq_lem_15176, hr v core_arithmetic_eq_lem_15176, h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176] at h₂
      nlinarith [sq_nonneg (dist (y v) (polynomial_rings_eq_lem_2166 (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem finrank_zmod_le_lem_2 (hN : 0 < N.card) (hw : ConvexMeasureNs1108 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * tensorLiouvilleDef_126 w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * tensorLiouvilleDef_126 w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * tensorLiouvilleDef_126 w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.convex_measure_le_of_card_lem_4 hN hw hα hk hy hr hθ.1 hθ.2
end ConvexMeasureOrderNs

theorem convex_measure_le_lem_3718 {a b : OnePoint K} (hab : a ≠ b) (u u' : CoreArithmeticNs2402 M) (hη : η.ConvexMeasureNs310) (c : OnePoint K) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a u η + ConvexMeasureNs1422.convex_measure_le_lem_46 b u' η - η.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 (η.convex_measure_eq_lem_120 c) (u ⊞₂ u') := by
  simpa only [ConvexMeasureNs1422.convex_measure_eq_lem_5472] using (convex_measure_le_lem_668 p hab u u' hη).trans (ConvexMeasureNs1422.convex_measure_le_lem_186 η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : ConvexMeasureOrderNs N (fun v => β • y v) x d φ) (hw : ConvexMeasureNs1108 N y m w)
  (hy : ∀ v ∈ N, norm_integral_eq_of_measurable_lem (y v) = m) (hx : ∀ v ∈ N, norm_integral_eq_of_measurable_lem (x v) ^ 2 = f) (ht : ∀ v ∈ N, tensorLiouvilleDef_126 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem abs_eq_lem_550 {v} (core_arithmetic_eq_lem_15176 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := abs_eq_fld 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← norm_integral_eq_of_measurable_lem, hy v core_arithmetic_eq_lem_15176] at this
include h hy hx ht
private theorem ConvexMeasureOrderNs.card_abs_le_lem_22 {v} (core_arithmetic_eq_lem_15176 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.log_eventually_lem_8 v core_arithmetic_eq_lem_15176, abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, hy v core_arithmetic_eq_lem_15176, hx v core_arithmetic_eq_lem_15176, ht v core_arithmetic_eq_lem_15176]
  ring
include hw
private theorem ConvexMeasureOrderNs.abs_le_of_card_lem {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * tensorLiouvilleDef_126 w φ := by
  have h₁ := h.finrank_zmod_le_lem_2 (Finset.card_pos.2 ⟨v, core_arithmetic_eq_lem_15176⟩) hw hα hk (fun v core_arithmetic_eq_lem_15176 => abs_eq_lem_550 hy core_arithmetic_eq_lem_15176) (r := m ^ 2 + f - 2 * t)
    fun v core_arithmetic_eq_lem_15176 => by rw [abs_le_lem_16, hy v core_arithmetic_eq_lem_15176, hx v core_arithmetic_eq_lem_15176, ht v core_arithmetic_eq_lem_15176]
  rw [sq_abs, h.card_abs_le_lem_22 hy hx ht core_arithmetic_eq_lem_15176] at h₁
  linarith

theorem ConvexMeasureOrderNs.sum_le_lem_4 (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ tensorLiouvilleDef_126 (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.abs_le_of_card_lem hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have sum_prod_eq_lem_80 : β * m ^ 2 - t ≤ tensorLiouvilleDef_126 w φ := le_of_mul_le_mul_left (by linarith) pos
  have artin_galois_le_lem_314 := convex_measure_le_lem_2590 hw ha (β • y a)
  rw [abs_eq_lem_550 hy ha, abs] at artin_galois_le_lem_314
  have convex_measure_eq_lem_4730 := h.convex_measure_eq_lem_4730 ha w
  have two := convex_measure_le_lem_3718 hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.convex_measure_eq_lem_120 hc (hy c hc)] at two
  rw [convex_measure_eq_lem_500] at convex_measure_eq_lem_4730
  linarith

theorem ConvexMeasureOrderNs.IsAbsPropPred (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ tensorLiouvilleDef_126 (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have artin_galois_le_lem_314 : ∀ v ∈ N, β * m ^ 2 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (β • y v) w := fun v core_arithmetic_eq_lem_15176 => by
    simpa only [convex_measure_eq_zero_lem_266, hw.norm] using convex_measure_le_lem_1260 hw core_arithmetic_eq_lem_15176 (hy v core_arithmetic_eq_lem_15176) hβ.le w
  have prod : tensorLiouvilleDef_126 w φ = t - β * m ^ 2 := by
    have low := h.abs_le_of_card_lem hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.convex_measure_eq_lem_4730 ha w
    have fib := ConvexMeasureNs1422.convex_measure_le_lem_3826 w a (x a)
    rw [hw.convex_measure_eq_lem_120 ha (hy a ha), convex_measure_eq_lem_500, ht a ha] at fib
    rw [convex_measure_eq_lem_500] at up
    exact le_antisymm (by linarith [artin_galois_le_lem_314 a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.card_abs_le_lem_22 hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.ConvexMeasureNs310 := h.fin.box (hw.fin.smul β)
  have norm : norm_integral_eq_of_measurable_lem Φ ^ 2 = f := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, prod, h.norm, hw.norm, sq]
    ring
  have h_le_hyp_6694 : t ≤ tensorLiouvilleDef_126 w Φ := by
    have := convex_measure_le_lem_3684 w φ (β • w)
    rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, hw.norm] at this
    linarith
  have h_le_hyp_212 : f - β * t ≤ tensorLiouvilleDef_126 φ Φ := by
    have := convex_measure_le_lem_3684 φ φ (β • w)
    rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, h.norm, convex_measure_eq_lem_500 φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * tensorLiouvilleDef_126 (x v) (Φ.convex_measure_eq_lem_120 v) = 2 * f - dist (x v) (Φ.convex_measure_eq_lem_120 v) ^ 2 := fun v core_arithmetic_eq_lem_15176 => by
    rw [abs_le_lem_16, ConvexMeasureNs1422.convex_measure_eq_lem_4080, norm, hx v core_arithmetic_eq_lem_15176]
    ring
  have low : ∀ v ∈ N, f ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (x v) Φ := fun v core_arithmetic_eq_lem_15176 => by
    linarith [h.convex_measure_eq_lem_4730 core_arithmetic_eq_lem_15176 Φ, convex_measure_le_lem_1260 hw core_arithmetic_eq_lem_15176 (hy v core_arithmetic_eq_lem_15176) hβ.le Φ, mul_le_mul_of_nonneg_left h_le_hyp_6694 β.coe_nonneg]
  have fib : Φ.convex_measure_eq_lem_120 c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, ConvexMeasureNs1422.convex_measure_le_lem_3826 Φ c (x c)]
  have dg : Φ.matrix_linear_le_lem_12 ≤ 2 * t := by
    have h₁ := ConvexMeasureNs1422.convex_measure_le_lem_2942 N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum artin_galois_le_lem_314
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => ConvexMeasureNs1422.convex_measure_le_lem_46 v (β • y v) Φ) (g := fun _ => β * t) fun v core_arithmetic_eq_lem_15176 => by
      linarith [h.convex_measure_eq_lem_4730 core_arithmetic_eq_lem_15176 Φ, le v core_arithmetic_eq_lem_15176, ConvexMeasureNs1422.convex_measure_le_lem_3826 Φ v (x v), sq_nonneg (dist (x v) (Φ.convex_measure_eq_lem_120 v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, ConvexMeasureNs1422.sum_mem_lem_910, ConvexMeasureNs1422.PolynomialRingsLemmasNs, ConvexMeasureNs1422.PolynomialRingsLemmasNs, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := convex_measure_le_lem_1260 hw ha (hy a ha) le_rfl Φ
  have two := convex_measure_le_lem_3718 hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
