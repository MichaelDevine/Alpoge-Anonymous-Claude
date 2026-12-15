module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart4
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic940
import Proofs.CoreArithmetic.CoreArithmeticNs3408AbsEq676

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
open CoreArithmeticNs3408 hiding cont_abs_eq_lem_2
variable {V V' : Type} [Fintype V] [Fintype V']

theorem convex_measure_eq_lem_5086 (y : V → EuclideanPlaneR2) : PolynomialRingsNs1990 y = integralDef_36 (Set.range y) := by
  simp only [Flat.PolynomialRingsNs1990, integralDef_36, tensor_liouville_eq_lem_930]

section sets
variable {K K' : Set EuclideanPlaneR2}

theorem cont_abs_eq_lem_2 (hK : Bornology.IsBounded K) : Continuous (coreArithmeticDef_100 K) :=
  CoreArithmeticNs3408.cont_abs_eq_lem_2 hK

theorem convex_measure_eq_zero_lem_936 (p : EuclideanPlaneR2) : integralDef_36 {p} = 0 := by
  simp only [integralDef_36, tensor_liouville_eq_lem_818, integral_eq_zero_lem_34, zero_div]

private theorem convex_measure_eq_zero_lem_762 : integralDef_36 ∅ = 0 := by simp [integralDef_36, tensor_liouville_le_lem_158]

private theorem convex_measure_le_lem_2450 (h : K ⊆ K') (coeff_ne_zero_of_val_lem : K.Nonempty)
    (hK' : Bornology.IsBounded K') : integralDef_36 K ≤ integralDef_36 K' := by
  simpa using convex_measure_le_lem_1544 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [tensor_liouville_eq_zero_lem_46] using tensor_liouville_le_lem_196 h coeff_ne_zero_of_val_lem hK' θ

theorem abs_le_lem_2134 (hK : Bornology.IsBounded K) : 0 ≤ integralDef_36 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact convex_measure_eq_zero_lem_762.ge
  · exact (convex_measure_eq_zero_lem_936 p).ge.trans (convex_measure_le_lem_2450 (by simpa using hp) ⟨p, rfl⟩ hK)

theorem abs_le_lem_514 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : integralDef_36 K ≤ integralDef_36 K' := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact convex_measure_eq_zero_lem_762.le.trans (abs_le_lem_2134 hK')
  · exact convex_measure_le_lem_2450 h coeff_ne_zero_of_val_lem hK'

theorem convex_measure_eq_lem_2460 (hK : Bornology.IsBounded K) : integralDef_36 (convexHull ℝ K) = integralDef_36 K := by
  rw [integralDef_36, integralDef_36, abs_eq_lem_56 hK]

private theorem convex_measure_le_lem_2614 (p q : EuclideanPlaneR2) : integralDef_36 (Set.range ![p, q]) = dist p q := by
  simp only [integralDef_36, tensor_liouville_lt_lem_28, integral_eq_lem_306]; ring

theorem convex_measure_le_lem_4282 (hK : Bornology.IsBounded K) {p q : EuclideanPlaneR2} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ integralDef_36 K := by
  rw [← convex_measure_le_lem_2614]
  exact abs_le_lem_514 (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem convex_measure_eq_lem_3910 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : integralDef_36 (K + K') = integralDef_36 K + integralDef_36 K' := by
  simp only [integralDef_36, tensor_liouville_eq_lem_102 hK hK' h h']
  rw [intervalIntegral.integral_add ((cont_abs_eq_lem_2 hK).intervalIntegrable _ _)
    ((cont_abs_eq_lem_2 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem convex_measure_eq_lem_4994 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : integralDef_36 (t • K) = t * integralDef_36 K := by
  simp only [integralDef_36, tensor_liouville_eq_lem_378 K ht, intervalIntegral.integral_const_mul]; ring

theorem convex_measure_le_lem_1208 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : integralDef_36 K ≤ integralDef_36 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · rw [convex_measure_eq_zero_lem_762]; exact add_nonneg (abs_le_lem_2134 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine convex_measure_le_lem_1544 hK hK' 0 δ fun θ => tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [tensor_liouville_le_lem_222 θ p q, tensor_liouville_le_lem_12 hK' hq θ, tensor_liouville_eq_zero_lem_46 θ]

theorem convex_measure_le_lem_4130 (hK : Bornology.IsBounded K) (coeff_ne_zero_of_val_lem : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlaneR2, S.Nonempty ∧ (S : Set EuclideanPlaneR2) ⊆ K ∧ integralDef_36 K - ε ≤ integralDef_36 S := by
  obtain ⟨t, cardSumDef_10, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have sum_ne_zero_of_abs_lem : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set EuclideanPlaneR2), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := coeff_ne_zero_of_val_lem
  refine ⟨htf.toFinset, ?_, by simpa using cardSumDef_10, ?_⟩
  · obtain ⟨q, hq, -⟩ := sum_ne_zero_of_abs_lem p hp
    exact ⟨q, by simpa using hq⟩
  · have := convex_measure_le_lem_1208 (Finset.finite_toSet _).isBounded (by positivity) sum_ne_zero_of_abs_lem
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem convex_measure_eq_lem_5860 (y : V → EuclideanPlaneR2) : integralDef_24 y + integralDef_10 y = PolynomialRingsNs1990 y := by
  rw [convex_measure_eq_lem_5086, integralDef_36, integralDef_24, integralDef_10, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (cont_eq_lem_306 y).intervalIntegrable _ _

theorem convex_measure_le_lem_3032 (y : V → EuclideanPlaneR2) : 0 ≤ PolynomialRingsNs1990 y := by
  rw [convex_measure_eq_lem_5086]; exact abs_le_lem_2134 (tensor_liouville_le_lem_4 y)

theorem convex_measure_le_lem_1976 (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : PolynomialRingsNs1990 y ≤ PolynomialRingsNs1990 y' := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, ← convex_measure_eq_lem_2460 (tensor_liouville_le_lem_4 y')]
  exact abs_le_lem_514 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (tensor_liouville_le_lem_4 y'))

theorem convex_measure_le_lem_560 (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2) (h : Set.range y = Set.range y') :
    PolynomialRingsNs1990 y = PolynomialRingsNs1990 y' := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, h]

theorem convex_measure_eq_lem_1714 (y : V → EuclideanPlaneR2) {t : ℝ} (ht : 0 ≤ t) : PolynomialRingsNs1990 (fun v => t • y v) = t * PolynomialRingsNs1990 y := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, ← convex_measure_eq_lem_4994 (tensor_liouville_le_lem_4 y) ht, Set.smul_set_range]

theorem integrable_abs_eq_zero_lem (y : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) : PolynomialRingsNs1990 (fun v => y v + c) = PolynomialRingsNs1990 y := by
  cases isEmpty_or_nonempty V
  · exact congrArg PolynomialRingsNs1990 (funext fun v => isEmptyElim v)
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, integralDef_36, integralDef_36]
  simp only [tensor_liouville_eq_lem_752]
  rw [intervalIntegral.integral_add ((cont_eq_lem_306 y).intervalIntegrable _ _)
    ((cont_eq_lem_104 c).intervalIntegrable _ _), integral_eq_zero_lem_34, add_zero]

theorem convex_measure_eq_zero_lem_996 (p : EuclideanPlaneR2) : PolynomialRingsNs1990 (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [convex_measure_eq_lem_5086, Set.range_eq_empty, convex_measure_eq_zero_lem_762]
  · rw [convex_measure_eq_lem_5086, Set.range_const, convex_measure_eq_zero_lem_936]

theorem convex_measure_le_lem_110 (y y' : V → EuclideanPlaneR2) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    PolynomialRingsNs1990 y ≤ PolynomialRingsNs1990 y' + Real.pi * δ := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086]
  exact convex_measure_le_lem_1208 (tensor_liouville_le_lem_4 y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem convex_measure_eq_lem_4960 (p q : EuclideanPlaneR2) : PolynomialRingsNs1990 ![p, q] = dist p q := by rw [convex_measure_eq_lem_5086, convex_measure_le_lem_2614]

theorem integrable_abs_eq_lem_2 (p q r : EuclideanPlaneR2) : PolynomialRingsNs1990 ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |coreArithmeticDef_940 θ d| := fun d => (cont_eq_lem_104 d).abs
  have h2 := integral_eq_lem_374 (tensor_liouville_le_lem_4 ![p, q, r])
  simp only [abs_eq_lem_676] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    norm_abs_integral_eq_lem, norm_abs_integral_eq_lem, norm_abs_integral_eq_lem] at h2
  · rw [convex_measure_eq_lem_5086, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem abs_eq_lem_18 (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlaneR2) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, norm_abs_le_lem_144]; congr 1; simp; ring

theorem convex_measure_eq_lem_4750 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    PolynomialRingsNs1990 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := integral_eq_lem_384 (tensor_liouville_le_lem_4 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [integral_eq_lem_170 (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => core_arithmetic_eq_lem_25534 ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    integral_eq_lem_170 (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => core_arithmetic_eq_lem_3542 ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    integral_eq_lem_394, integral_eq_lem_394, abs_eq_lem_18, abs_eq_lem_18,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [convex_measure_eq_lem_5086]; simp at h2 ⊢; linarith

theorem convex_measure_le_lem_810 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem convex_measure_le_lem_1950 (k : V → EuclideanPlaneR2) (i : V) : k i 1 ≤ integralDef_24 k := by
  have := integral_le_of_cont_lem_10 Real.pi_pos.le (cont_eq_lem_104 (k i)) (cont_eq_lem_306 k)
    fun θ _ => tensor_liouville_le_lem_242 k i θ
  rw [integral_eq_lem_216] at this
  rw [integralDef_24]; linarith

theorem convex_measure_le_lem_4180 (k : V → EuclideanPlaneR2) (i : V) : -k i 1 ≤ integralDef_10 k := by
  have := integral_le_of_cont_lem_10 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (cont_eq_lem_104 (k i))
    (cont_eq_lem_306 k) fun θ _ => tensor_liouville_le_lem_242 k i θ
  rw [norm_integral_exists_lem_2] at this
  rw [integralDef_10]; linarith

theorem integrable_exists_lem [Nonempty V] (k : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) :
    integralDef_24 (fun v => k v + c) = integralDef_24 k + c 1 := by
  simp only [integralDef_24, tensor_liouville_eq_lem_752]
  rw [intervalIntegral.integral_add ((cont_eq_lem_306 k).intervalIntegrable _ _)
    ((cont_eq_lem_104 c).intervalIntegrable _ _), integral_eq_lem_216]; ring

theorem convex_measure_eq_lem_4610 (k : V → EuclideanPlaneR2) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    PolynomialRingsNs1990 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_24 k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have prop_fld_1970 : a ≤ a' := hi ▸ (h i).2.1
  have mvpoly_poly_ideal_exists_lem_42 : integralDef_24 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_24 k := by
    rw [integralDef_24, integralDef_24, integral_eq_lem_170 Real.pi_pos.le fun θ hθ => core_arithmetic_eq_lem_23586 k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : integralDef_10 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [integralDef_10, integral_eq_lem_170 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => core_arithmetic_eq_lem_4040 k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, integral_eq_lem_394, abs_eq_lem_18]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 prop_fld_1970)]; ring
  rw [← convex_measure_eq_lem_5860, mvpoly_poly_ideal_exists_lem_42, polynomial_rings_le_of_mvpoly_poly_lem_152]; ring

theorem convex_measure_le_of_norm_lem_4 (base : V → EuclideanPlaneR2) (k : V' → EuclideanPlaneR2) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    PolynomialRingsNs1990 (fun o : Option V => o.elim !₂[0, H] base) + integralDef_24 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      PolynomialRingsNs1990 (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (matrix_linear_eq_zero_lem_1390 ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := core_arithmetic_le_lem_4934 base k !₂[0, H] ⟨i0, matrix_linear_eq_zero_lem_1390⟩
  let f θ := coreArithmeticDef_100 (Set.range B) θ - coreArithmeticDef_100 (Set.range A) θ - coreArithmeticDef_100 (Set.range k) θ
  have hf : Continuous f := ((cont_eq_lem_306 B).sub (cont_eq_lem_306 A)).sub
    (cont_eq_lem_306 k)
  have core_arithmetic_le_lem_4728 := integral_le_of_cont_lem_4 hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, core_arithmetic_le_of_norm_lem_22 hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have core_arithmetic_le_lem_2850 := integral_le_of_cont_lem_4 hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [core_arithmetic_le_lem_5960 base k !₂[0, H] (θ := θ) fun v =>
      core_arithmetic_le_lem_5510 hH hϖ hY (hb v) hθ.1 hθ.2]
  have core_arithmetic_le_lem_3670 := integral_le_of_cont_lem_4 (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, core_arithmetic_le_of_norm_lem_2 (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (integralDef_24 B - integralDef_24 A - integralDef_24 k) := by
    simp only [f, integralDef_24]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (cont_eq_lem_306 _).intervalIntegrable _ _
      | exact ((cont_eq_lem_306 _).sub (cont_eq_lem_306 _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : integralDef_10 A ≤ integralDef_10 B := by
    rw [integralDef_10, integralDef_10]; gcongr
    exact integral_le_of_cont_lem_10 (by linarith [Real.pi_pos]) (cont_eq_lem_306 A)
      (cont_eq_lem_306 B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← convex_measure_eq_lem_5860 A, ← convex_measure_eq_lem_5860 B]
  nlinarith

theorem convex_measure_eq_lem_2854 (y : V → EuclideanPlaneR2) {u v : V} {H : ℝ} (hu : y u = 0) (core_arithmetic_eq_lem_15176 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlaneR2) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    PolynomialRingsNs1990 (fun o : Option V => o.elim b y) - PolynomialRingsNs1990 y = PolynomialRingsNs1990 ![0, !₂[0, H], b] - H := by
  have e := core_arithmetic_eq_lem_8558 y hu core_arithmetic_eq_lem_15176 hy b hb
  have key := le_antisymm
    (convex_measure_le_lem_424 (tensor_liouville_le_lem_4 _) (tensor_liouville_le_lem_4 _) (tensor_liouville_le_lem_4 _)
      (tensor_liouville_le_lem_4 _) fun θ => (e θ).le)
    (convex_measure_le_lem_424 (tensor_liouville_le_lem_4 _) (tensor_liouville_le_lem_4 _) (tensor_liouville_le_lem_4 _)
      (tensor_liouville_le_lem_4 _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [core_arithmetic_eq_lem_15176] using (hy v).2.1
  have hE : PolynomialRingsNs1990 ![(0 : EuclideanPlaneR2), !₂[0, H]] = H := by
    rw [convex_measure_eq_lem_4960, dist_comm, dist_zero_right, norm_abs_le_lem_144]; simp [Real.sqrt_sq hH]
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, key, ← convex_measure_eq_lem_5086 ![(0 : EuclideanPlaneR2), !₂[0, H]], hE]

theorem convex_measure_eq_lem_5630 (F : Flat) (h : F.WittSubspaceNs908) : ∃ G : Flat, G.WittSubspaceNs908 ∧
    ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : EuclideanPlaneR2 → EuclideanPlaneR2 := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [abs_eq_lem_18, dist_eq_norm, norm_abs_le_lem_144]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : EuclideanPlaneR2), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.toLogPlacedTensorCost.tensorLiouvilleDef_10 r, fun p q => by rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end PlacedTensorLiouville.LiouvilleMeasureExtraction
