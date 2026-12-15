module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart4
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic940
import Proofs.CoreArithmetic.CoreArithmeticNs3408AbsEq174

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem convex_measure_eq_lem_5086 (y : V → EuclideanPlaneR2) : PolynomialRingsNs1990 y = integralDef_36 (Set.range y) := by
  simp only [PolynomialRingsNs1990, integralDef_36, CoreArithmeticNs3408.tensor_liouville_eq_lem_930]

theorem convex_measure_eq_lem_5860 (y : V → EuclideanPlaneR2) : integralDef_24 y + integralDef_10 y = PolynomialRingsNs1990 y := by
  have hc := CoreArithmeticNs3408.cont_eq_lem_306 y
  rw [convex_measure_eq_lem_5086, integralDef_24, integralDef_10, integralDef_36, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set EuclideanPlaneR2}

theorem cont_abs_eq_lem_2 (hK : Bornology.IsBounded K) : Continuous (coreArithmeticDef_100 K) := CoreArithmeticNs3408.cont_abs_eq_lem_2 hK

theorem convex_measure_eq_zero_lem_936 (p : EuclideanPlaneR2) : integralDef_36 {p} = 0 := by
  simp only [integralDef_36, CoreArithmeticNs3408.tensor_liouville_eq_lem_818, CoreArithmeticNs3408.integral_eq_zero_lem_34, zero_div]

private theorem convex_measure_eq_zero_lem_762 : integralDef_36 ∅ = 0 := by simp [integralDef_36, CoreArithmeticNs3408.tensor_liouville_le_lem_158]

private theorem convex_measure_le_lem_2450 (h : K ⊆ K') (coeff_ne_zero_of_val_lem : K.Nonempty) (hK' : Bornology.IsBounded K') :
    integralDef_36 K ≤ integralDef_36 K' := by
  simpa using CoreArithmeticNs3408.convex_measure_le_lem_1544 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [CoreArithmeticNs3408.tensor_liouville_eq_zero_lem_46] using CoreArithmeticNs3408.tensor_liouville_le_lem_196 h coeff_ne_zero_of_val_lem hK' θ

theorem abs_le_lem_2134 (hK : Bornology.IsBounded K) : 0 ≤ integralDef_36 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact convex_measure_eq_zero_lem_762.ge
  · exact convex_measure_eq_zero_lem_936 p ▸ convex_measure_le_lem_2450 (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem abs_le_lem_514 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : integralDef_36 K ≤ integralDef_36 K' := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact convex_measure_eq_zero_lem_762 ▸ abs_le_lem_2134 hK'
  · exact convex_measure_le_lem_2450 h coeff_ne_zero_of_val_lem hK'

theorem convex_measure_eq_lem_2460 (hK : Bornology.IsBounded K) : integralDef_36 (convexHull ℝ K) = integralDef_36 K := by
  rw [integralDef_36, integralDef_36, CoreArithmeticNs3408.abs_eq_lem_56 hK]

private theorem convex_measure_le_lem_2614 (p q : EuclideanPlaneR2) : integralDef_36 (Set.range ![p, q]) = dist p q := by
  simp only [integralDef_36, CoreArithmeticNs3408.tensor_liouville_lt_lem_28, CoreArithmeticNs3408.integral_eq_lem_306]
  ring

theorem convex_measure_le_lem_4282 (hK : Bornology.IsBounded K) {p q : EuclideanPlaneR2} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ integralDef_36 K := by
  rw [← convex_measure_le_lem_2614]
  refine abs_le_lem_514 ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem convex_measure_eq_lem_3910 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    integralDef_36 (K + K') = integralDef_36 K + integralDef_36 K' := by
  simp only [integralDef_36, CoreArithmeticNs3408.tensor_liouville_eq_lem_102 hK hK' h h']
  rw [intervalIntegral.integral_add ((cont_abs_eq_lem_2 hK).intervalIntegrable _ _)
    ((cont_abs_eq_lem_2 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem convex_measure_eq_lem_4994 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : integralDef_36 (t • K) = t * integralDef_36 K := by
  have _ := hK
  simp only [integralDef_36, CoreArithmeticNs3408.tensor_liouville_eq_lem_378 K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem convex_measure_le_lem_1208 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    integralDef_36 K ≤ integralDef_36 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact convex_measure_eq_zero_lem_762 ▸ add_nonneg (abs_le_lem_2134 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine CoreArithmeticNs3408.convex_measure_le_lem_1544 hK hK' 0 δ fun θ => CoreArithmeticNs3408.tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [CoreArithmeticNs3408.tensor_liouville_eq_zero_lem_46]
  linarith [CoreArithmeticNs3408.tensor_liouville_le_lem_222 θ p q, CoreArithmeticNs3408.tensor_liouville_le_lem_12 hK' hq θ]

theorem convex_measure_le_lem_4130 (hK : Bornology.IsBounded K) (coeff_ne_zero_of_val_lem : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlaneR2, S.Nonempty ∧ (S : Set EuclideanPlaneR2) ⊆ K ∧ integralDef_36 K - ε ≤ integralDef_36 S := by
  have val_prod_le_lem_4 : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded val_prod_le_lem_4 _ hδ
  have h_step_hyp_47996 : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset EuclideanPlaneR2 using hfin
  obtain ⟨p, hp⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨q, hq, -⟩ := h_step_hyp_47996 p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := convex_measure_le_lem_1208 S.finite_toSet.isBounded hδ.le h_step_hyp_47996
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem convex_measure_le_lem_3032 (y : V → EuclideanPlaneR2) : 0 ≤ PolynomialRingsNs1990 y := convex_measure_eq_lem_5086 y ▸ abs_le_lem_2134 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 y)

theorem convex_measure_le_lem_1976 (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    PolynomialRingsNs1990 y ≤ PolynomialRingsNs1990 y' := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, ← convex_measure_eq_lem_2460 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 y')]
  exact abs_le_lem_514 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 y'))

theorem convex_measure_le_lem_560 (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2) (h : Set.range y = Set.range y') : PolynomialRingsNs1990 y = PolynomialRingsNs1990 y' := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, h]

theorem convex_measure_eq_lem_1714 (y : V → EuclideanPlaneR2) {t : ℝ} (ht : 0 ≤ t) : PolynomialRingsNs1990 (fun v => t • y v) = t * PolynomialRingsNs1990 y := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, ← convex_measure_eq_lem_4994 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 y) ht, Set.smul_set_range]

theorem integrable_abs_eq_zero_lem (y : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) : PolynomialRingsNs1990 (fun v => y v + c) = PolynomialRingsNs1990 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact convex_measure_le_lem_560 _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [convex_measure_eq_lem_5086, integralDef_36, CoreArithmeticNs3408.tensor_liouville_eq_lem_752]
  rw [intervalIntegral.integral_add ((CoreArithmeticNs3408.cont_eq_lem_306 y).intervalIntegrable _ _)
    ((CoreArithmeticNs3408.cont_eq_lem_104 c).intervalIntegrable _ _), CoreArithmeticNs3408.integral_eq_zero_lem_34, add_zero]

theorem convex_measure_eq_zero_lem_996 (p : EuclideanPlaneR2) : PolynomialRingsNs1990 (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (convex_measure_le_lem_3032 _)
  rw [convex_measure_eq_lem_5086, ← convex_measure_eq_zero_lem_936 p]
  exact abs_le_lem_514 Set.range_const_subset Bornology.isBounded_singleton

theorem convex_measure_le_lem_110 (y y' : V → EuclideanPlaneR2) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    PolynomialRingsNs1990 y ≤ PolynomialRingsNs1990 y' + Real.pi * δ := by
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086]
  refine convex_measure_le_lem_1208 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem convex_measure_eq_lem_4960 (p q : EuclideanPlaneR2) : PolynomialRingsNs1990 ![p, q] = dist p q := by rw [convex_measure_eq_lem_5086, convex_measure_le_lem_2614]

theorem integrable_abs_eq_lem_2 (p q r : EuclideanPlaneR2) : PolynomialRingsNs1990 ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : EuclideanPlaneR2, IntervalIntegrable (fun θ => |coreArithmeticDef_940 θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (CoreArithmeticNs3408.cont_eq_lem_104 d).abs.intervalIntegrable _ _
  have h := CoreArithmeticNs3408.integral_eq_lem_374 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 ![p, q, r])
  simp only [CoreArithmeticNs3408.abs_eq_lem_676] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), CoreArithmeticNs3408.norm_abs_integral_eq_lem, CoreArithmeticNs3408.norm_abs_integral_eq_lem,
    CoreArithmeticNs3408.norm_abs_integral_eq_lem] at h
  rw [convex_measure_eq_lem_5086, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem abs_eq_lem_18 (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlaneR2) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, CoreArithmeticNs3408.norm_abs_le_lem_144]
  congr 1
  simp; ring

theorem convex_measure_eq_lem_4750 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    PolynomialRingsNs1990 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := CoreArithmeticNs3408.integral_eq_lem_384 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [CoreArithmeticNs3408.integral_eq_lem_170 (by linarith) fun θ hθ => CoreArithmeticNs3408.core_arithmetic_eq_lem_25534 (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    CoreArithmeticNs3408.integral_eq_lem_170 (by linarith) fun θ hθ => CoreArithmeticNs3408.core_arithmetic_eq_lem_3542 (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    CoreArithmeticNs3408.integral_eq_lem_394, CoreArithmeticNs3408.integral_eq_lem_394, abs_eq_lem_18, abs_eq_lem_18, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [convex_measure_eq_lem_5086]
  linarith

theorem convex_measure_le_lem_810 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have log_height_le_lem_26 : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have h_prod_mem_hyp_4 : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have h_eq_hyp_914 : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, h_eq_hyp_914]
  constructor <;> linarith

theorem convex_measure_le_lem_1950 (k : V → EuclideanPlaneR2) (i : V) : k i 1 ≤ integralDef_24 k := by
  have h := CoreArithmeticNs3408.integral_le_of_cont_lem_10 Real.pi_pos.le (CoreArithmeticNs3408.cont_eq_lem_104 (k i)) (CoreArithmeticNs3408.cont_eq_lem_306 k)
    fun θ _ => CoreArithmeticNs3408.tensor_liouville_le_lem_242 k i θ
  rw [CoreArithmeticNs3408.integral_eq_lem_216] at h
  unfold integralDef_24
  linarith

theorem convex_measure_le_lem_4180 (k : V → EuclideanPlaneR2) (i : V) : -k i 1 ≤ integralDef_10 k := by
  have h := CoreArithmeticNs3408.integral_le_of_cont_lem_10 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (CoreArithmeticNs3408.cont_eq_lem_104 (k i)) (CoreArithmeticNs3408.cont_eq_lem_306 k) fun θ _ => CoreArithmeticNs3408.tensor_liouville_le_lem_242 k i θ
  rw [CoreArithmeticNs3408.norm_integral_exists_lem_2] at h
  unfold integralDef_10
  linarith

theorem integrable_exists_lem [Nonempty V] (k : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) : integralDef_24 (fun v => k v + c) = integralDef_24 k + c 1 := by
  simp only [integralDef_24, CoreArithmeticNs3408.tensor_liouville_eq_lem_752]
  rw [intervalIntegral.integral_add ((CoreArithmeticNs3408.cont_eq_lem_306 k).intervalIntegrable _ _)
    ((CoreArithmeticNs3408.cont_eq_lem_104 c).intervalIntegrable _ _), CoreArithmeticNs3408.integral_eq_lem_216]
  ring

theorem convex_measure_eq_lem_4610 (k : V → EuclideanPlaneR2) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    PolynomialRingsNs1990 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_24 k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have prop_fld_1970 : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have mvpoly_poly_ideal_exists_lem_42 : integralDef_24 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_24 k := by
    rw [integralDef_24, integralDef_24, CoreArithmeticNs3408.integral_eq_lem_170 hπ.le fun θ hθ => CoreArithmeticNs3408.core_arithmetic_eq_lem_23586 k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : integralDef_10 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have h_mem_hyp_3698 : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [integralDef_10, two_mul Real.pi, CoreArithmeticNs3408.integral_eq_lem_170 (by linarith) fun θ hθ => CoreArithmeticNs3408.core_arithmetic_eq_lem_4040 k h (h_mem_hyp_3698 θ hθ),
      CoreArithmeticNs3408.integral_eq_lem_394, abs_eq_lem_18, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 prop_fld_1970)]
    simp; ring
  rw [← convex_measure_eq_lem_5860, mvpoly_poly_ideal_exists_lem_42, polynomial_rings_le_of_mvpoly_poly_lem_152, add_assoc]

theorem convex_measure_le_of_norm_lem_4 (base : V → EuclideanPlaneR2) (k : V' → EuclideanPlaneR2) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    PolynomialRingsNs1990 (fun o : Option V => o.elim !₂[0, H] base) + integralDef_24 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      PolynomialRingsNs1990 (Sum.elim base fun i => !₂[0, H] + k i) := by
  have coeff_ne_zero_of_val_lem : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := CoreArithmeticNs3408.core_arithmetic_le_lem_4934 base k !₂[0, H] h0
  set A : Option V → EuclideanPlaneR2 := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → EuclideanPlaneR2 := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => coreArithmeticDef_100 (Set.range B) θ - coreArithmeticDef_100 (Set.range A) θ - coreArithmeticDef_100 (Set.range k) θ with hf
  have h_step_hyp_61688 := CoreArithmeticNs3408.cont_eq_lem_306 A
  have h_eq_hyp_5226 := CoreArithmeticNs3408.cont_eq_lem_306 B
  have h_eq_hyp_9468 := CoreArithmeticNs3408.cont_eq_lem_306 k
  have hcf : Continuous f := (h_eq_hyp_5226.fun_sub h_step_hyp_61688).fun_sub h_eq_hyp_9468
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have h_ne_zero_hyp_34 : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have h_ne_zero_hyp_1598 : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have h_step_hyp_23498 : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have h_step_hyp_6334 : ψ ≤ Real.pi / 2 := min_le_right _ _
  have h_eq_hyp_5276 := CoreArithmeticNs3408.integral_le_of_cont_lem_4 (c := -(δ * (Y / H))) h_ne_zero_hyp_34 hcf fun θ hθ => by
    linarith [hmono θ, CoreArithmeticNs3408.core_arithmetic_le_of_norm_lem_22 hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have polynomial_rings_mem_lem_436 := CoreArithmeticNs3408.integral_le_of_cont_lem_4 (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [CoreArithmeticNs3408.core_arithmetic_le_lem_5960 base k !₂[0, H] fun v => CoreArithmeticNs3408.core_arithmetic_le_lem_5510 hH hϖ hY (hb v) hθ.1 hθ.2]
  have h_eq_hyp_8238 := CoreArithmeticNs3408.integral_le_of_cont_lem_4 (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, CoreArithmeticNs3408.core_arithmetic_le_of_norm_lem_2 (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (integralDef_24 B - integralDef_24 A - integralDef_24 k) := by
    rw [intervalIntegral.integral_sub ((h_eq_hyp_5226.fun_sub h_step_hyp_61688).intervalIntegrable _ _) (h_eq_hyp_9468.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h_eq_hyp_5226.intervalIntegrable _ _) (h_step_hyp_61688.intervalIntegrable _ _), integralDef_24, integralDef_24, integralDef_24]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : integralDef_10 A ≤ integralDef_10 B :=
    div_le_div_of_nonneg_right (CoreArithmeticNs3408.integral_le_of_cont_lem_10 (by linarith) h_step_hyp_61688 h_eq_hyp_5226 fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (h_ne_zero_hyp_34.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right h_step_hyp_23498 hδ
  have matrix_linear_eq_lem_9940 : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg h_ne_zero_hyp_34 (mul_nonneg hδ (h_ne_zero_hyp_34.trans hφ1))
  have matrix_linear_eq_lem_662 : 0 ≤ ψ * δ := mul_nonneg h_ne_zero_hyp_1598 hδ
  rw [← convex_measure_eq_lem_5860, ← convex_measure_eq_lem_5860]
  linarith

theorem convex_measure_eq_lem_2854 (y : V → EuclideanPlaneR2) {u v : V} {H : ℝ} (hu : y u = 0) (core_arithmetic_eq_lem_15176 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlaneR2) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    PolynomialRingsNs1990 (fun o : Option V => o.elim b y) - PolynomialRingsNs1990 y = PolynomialRingsNs1990 ![0, !₂[0, H], b] - H := by
  have h_step_hyp_6826 : PolynomialRingsNs1990 ![0, !₂[0, H]] = H := by
    rw [convex_measure_eq_lem_4960, dist_zero_left, CoreArithmeticNs3408.norm_abs_le_lem_144]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := CoreArithmeticNs3408.core_arithmetic_eq_lem_8558 y hu core_arithmetic_eq_lem_15176 hy b hb
  conv_rhs => enter [2]; rw [← h_step_hyp_6826]
  simp only [convex_measure_eq_lem_5086]
  exact le_antisymm
    (CoreArithmeticNs3408.convex_measure_le_lem_424 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _)
      (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) fun θ => (h θ).le)
    (CoreArithmeticNs3408.convex_measure_le_lem_424 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _)
      (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) fun θ => (h θ).ge)

theorem convex_measure_eq_lem_5630 (F : Flat) (h : F.WittSubspaceNs908) : ∃ G : Flat, G.WittSubspaceNs908 ∧
    ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : EuclideanPlaneR2 → EuclideanPlaneR2 := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [abs_eq_lem_18, dist_eq_norm, CoreArithmeticNs3408.norm_abs_le_lem_144, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have supp_deg_mem_lem : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toLogPlacedTensorCost.tensorLiouvilleDef_10 σ, fun p q => by rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← supp_deg_mem_lem] at hx
  exact hx

end PlacedTensorLiouville.LiouvilleMeasureExtraction
