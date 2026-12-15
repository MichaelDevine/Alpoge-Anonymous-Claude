module

public import Proofs.ArtinGalois.ConvexMeasureIncNsLogLe656
public import Proofs.ArtinGalois.ArtinDedekindLSeriesSumLeAbs
import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart15

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs102

variable {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt}

theorem prime_spectrum_log_le_lem_2 (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) : 0 ≤ h.galoisLogCardDef p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem polynomial_rings_le_lem_10 (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) : 0 ≤ matrixLinearDef_20 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (prime_spectrum_log_le_lem_2 h p) (S p).artin_galois_le_lem_98

theorem artin_galois_eq_lem_6290 {S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p} (ν : ArtinGaloisNs296 S) (y : h.W.M.F) : ν.CoreArithmeticNs3580 y.matrix_linear_eq_lem_3254 = ν.CoreArithmeticNs3580 y := by
  have h_eq_hyp_7622 : h.height_2 y.matrix_linear_eq_lem_3254 = h.height_2 y := ConvexMeasureBasicNs2.convex_measure_eq_lem_6692 h.toExt (-y.integrable_integral_eq_of_tendsto_lem) y
  have hs : ∑ p ∈ ν.supp, h.galoisLogCardDef p * ((S p).off y.matrix_linear_eq_lem_3254 + (S p).b y.matrix_linear_eq_lem_3254 (ν.n p)) =
      ∑ p ∈ ν.supp, h.galoisLogCardDef p * ((S p).off y + (S p).b y (ν.n p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have e := (S p).norm_iff_lem.convex_measure_eq_lem_1024 1 (-y.integrable_integral_eq_of_tendsto_lem) y (ν.n p)
    rw [one_smul, NNReal.coe_one, one_mul] at e
    have e' : (S p).b y.matrix_linear_eq_lem_3254 (ν.n p) = (S p).b y (ν.n p) := e
    rw [← (S p).artin_galois_exists_lem_540 y, e']
  simp only [ArtinGaloisNs296.CoreArithmeticNs3580]
  rw [h_eq_hyp_7622, hs]

theorem sum_mem_lem_1648 {S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p} (ν : ArtinGaloisNs296 S) (y : h.W.M.F) :
    ν.CoreArithmeticNs3580 y = CoreArithmeticNs1650 S ν.supp y - ∑ p ∈ ν.supp, h.galoisLogCardDef p * (S p).b y (ν.n p) := by
  simp only [ArtinGaloisNs296.CoreArithmeticNs3580, CoreArithmeticNs1650, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
theorem sum_mem_of_disjoint_lem_4 {S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p} (ν h_step_hyp_13548 : ArtinGaloisNs296 S) {cn matrix_linear_prop_of_prime_lem_26 : Finset (CoreArithmeticNs226 L)} (hd : Disjoint cn matrix_linear_prop_of_prime_lem_26)
    (hQ : h_step_hyp_13548.supp = cn ∪ matrix_linear_prop_of_prime_lem_26) (h_le_hyp_2628 : ∀ p ∈ matrix_linear_prop_of_prime_lem_26, h_step_hyp_13548.n p = ν.n p) (core_arithmetic_mem_lem_832 : ∀ p ∈ cn, h_step_hyp_13548.n p = Chain2.o)
    (y : h.W.M.F) : h_step_hyp_13548.CoreArithmeticNs3580 y = CoreArithmeticNs1650 S (cn ∪ matrix_linear_prop_of_prime_lem_26) y - ∑ p ∈ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * (S p).b y (ν.n p) := by
  rw [sum_mem_lem_1648 h_step_hyp_13548 y, hQ, Finset.sum_union hd]
  have e1 : ∑ p ∈ cn, h.galoisLogCardDef p * (S p).b y (h_step_hyp_13548.n p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [core_arithmetic_mem_lem_832 p hp, show (S p).b y Chain2.o = 0 from (S p).norm_iff_lem.convex_measure_eq_zero_lem_268 y, mul_zero]
  have e2 : ∑ p ∈ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * (S p).b y (h_step_hyp_13548.n p) = ∑ p ∈ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * (S p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by rw [h_le_hyp_2628 p hp]
  rw [e1, e2, zero_add]

theorem artin_galois_le_lem_3404 (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) {y : h.W.M.F} {R B δ₀ : ℝ}
    (hy : h.IsRat y R B) (hp : norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ δ₀) : CoreArithmeticNs1650 S s y ≤ B + δ₀ * matrixLinearDef_20 S s := by
  have key : ∀ p ∈ s, -(h.galoisLogCardDef p * (S p).off y) ≤ h.galoisLogCardDef p * (δ₀ * (S p).len) := by
    intro p _
    have e := (S p).matrix_linear_prop_lem_2210 y hy.mean
    have e2 : norm_integral_eq_of_measurable_lem (absDef_564 y) * (S p).len ≤ δ₀ * (S p).len := mul_le_mul_of_nonneg_right hp (S p).artin_galois_le_lem_98
    have matrix_linear_eq_lem_9940 : -(S p).off y ≤ δ₀ * (S p).len := by linarith
    calc -(h.galoisLogCardDef p * (S p).off y) = h.galoisLogCardDef p * (-(S p).off y) := by ring
      _ ≤ h.galoisLogCardDef p * (δ₀ * (S p).len) := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (prime_spectrum_log_le_lem_2 h p)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have ht : δ₀ * matrixLinearDef_20 S s = ∑ p ∈ s, h.galoisLogCardDef p * (δ₀ * (S p).len) := by
    unfold matrixLinearDef_20
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold CoreArithmeticNs1650
  linarith [hy.ht]

theorem log_le_lem_184 {R R' δ₀ A : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_le_hyp_11598 : 20 * δ₀ ≤ 1) (hA : 1 ≤ A) (hR1 : 1 ≤ R')
    (hR' : R' ≤ 3 * R) :
    R' * Real.log (2 * R' / (δ₀ / A)) ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
  have hRA : 1 ≤ R * A := by nlinarith
  have hX : 20 ≤ R * A / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have h_norm_lt_hyp_42 : 0 < R * A / δ₀ := by linarith
  have e : 2 * R' / (δ₀ / A) = 2 * R' * A / δ₀ := by
    field_simp
  have h1 : 2 * R' / (δ₀ / A) ≤ 6 * (R * A / δ₀) := by
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₀.le
  have IsSumExistsPred28 : 1 ≤ 2 * R' / (δ₀ / A) := by
    rw [e, le_div_iff₀ hδ₀]
    nlinarith
  have hpos : 0 < 2 * R' / (δ₀ / A) := by linarith
  have h_log_hyp_282 : Real.log (2 * R' / (δ₀ / A)) ≤ Real.log 6 + Real.log (R * A / δ₀) := by
    rw [← Real.log_mul (by norm_num) h_norm_lt_hyp_42.ne']
    exact Real.log_le_log hpos h1
  have h_eq_hyp_1320 : Real.log 6 ≤ Real.log (R * A / δ₀) := Real.log_le_log (by norm_num) (by linarith)
  have h_log_le_hyp_386 : 1 ≤ Real.log (R * A / δ₀) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R * A / δ₀) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * R' / (δ₀ / A)) := Real.log_nonneg IsSumExistsPred28
  calc R' * Real.log (2 * R' / (δ₀ / A)) ≤ (3 * R) * (2 * Real.log (R * A / δ₀)) :=
        mul_le_mul hR' (by linarith) h_log_le_hyp_998 (by linarith)
    _ = 6 * (R * Real.log (R * A / δ₀)) := by ring
    _ ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
        have hq : Real.log (R * A / δ₀) ≤ Real.log (R * A / δ₀) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ R)
        linarith

theorem log_le_lem_262 {R R₂ δ₀ Θ W : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_le_hyp_11598 : 20 * δ₀ ≤ 1) (hΘ : 0 ≤ Θ)
    (hW : 0 ≤ W) (hR1 : 1 ≤ R₂) (hR₂ : R₂ ≤ 6 * R) :
    R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by
  have hpos : 0 < 2 * R₂ * (1 + Θ) := by positivity
  have hle : 2 * R₂ * (1 + Θ) ≤ R * (1 + Θ + W) / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    calc 2 * R₂ * (1 + Θ) * δ₀ = R₂ * ((1 + Θ) * (2 * δ₀)) := by ring
      _ ≤ (6 * R) * ((1 + Θ) * (2 * δ₀)) := mul_le_mul_of_nonneg_right hR₂ (by positivity)
      _ = R * (1 + Θ) * (12 * δ₀) := by ring
      _ ≤ R * (1 + Θ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R * (1 + Θ + W) := by nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * R₂ * (1 + Θ)) := Real.log_nonneg (by nlinarith)
  have h_log_hyp_370 : Real.log (2 * R₂ * (1 + Θ)) ≤ Real.log (R * (1 + Θ + W) / δ₀) := Real.log_le_log hpos hle
  have hsq : Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ Real.log (R * (1 + Θ + W) / δ₀) ^ 2 := by nlinarith
  calc R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ (6 * R) * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 :=
        mul_le_mul hR₂ hsq (sq_nonneg _) (by linarith)
    _ = 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by ring

end ArtinGaloisNs102

open Classical in
theorem ConvexMeasureIncNs.disjoint_le_lem_4 : ∃ C : ℝ, 0 < C ∧ ∀ (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ), CoreArithmeticNs134 h artinGaloisDef_1328 m0 →
    ∀ (c : ArtinGaloisStruct10 h.toExt) (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (ν h_step_hyp_13548 : ArtinGaloisNs296 S) (cn matrix_linear_prop_of_prime_lem_26 : Finset (CoreArithmeticNs226 L)),
    Disjoint cn matrix_linear_prop_of_prime_lem_26 → ν.supp = cn ∪ matrix_linear_prop_of_prime_lem_26 → h_step_hyp_13548.supp = cn ∪ matrix_linear_prop_of_prime_lem_26 → (∀ p ∈ matrix_linear_prop_of_prime_lem_26, h_step_hyp_13548.n p = ν.n p) →
    (∀ p ∈ cn, h_step_hyp_13548.n p = Chain2.o) →
    ∀ (yp mvpolyPolyDef_1426 y₂ : h.W.M.F) (R B₁ B₂ B₃ δ₀ W : ℝ), 1 ≤ R → h.IsRat yp R B₁ → h.IsRat mvpolyPolyDef_1426 R B₂ →
    h.IsRat y₂ R B₃ → norm_integral_eq_of_measurable_lem (absDef_564 yp) ≤ δ₀ → norm_integral_eq_of_measurable_lem (absDef_564 mvpolyPolyDef_1426) ≤ δ₀ → norm_integral_eq_of_measurable_lem (absDef_564 y₂) ≤ δ₀ → 0 < δ₀ →
    20 * δ₀ * (1 + matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26)) ≤ 1 → 0 ≤ W →
    ∑ p ∈ cn ∪ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * dist (ν.n p) Chain2.o ≤ W →
    ∃ p₁ p₂ : h.W.M.F, p₁.integrable_integral_eq_of_tendsto_lem = 0 ∧ p₂.integrable_integral_eq_of_tendsto_lem = 0 ∧
      dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) ≤ 8 * (δ₀ / (1 + matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26) + W)) ∧
      dist p₂ (p₁ ⊞₂ y₂) ≤ 8 * (δ₀ / (1 + matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26) + W)) ∧
      ν.CoreArithmeticNs3580 p₁ ≤ B₁ + B₂ - ∑ p ∈ cn ∪ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * ((S p).b yp (ν.n p) + (S p).b mvpolyPolyDef_1426 (ν.n p)) +
          (C * artinGaloisDef_1328 * R * Real.log (R * (1 + matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26) + W) / δ₀) ^ 2 + 10) ∧
      h_step_hyp_13548.CoreArithmeticNs3580 p₁ = ν.CoreArithmeticNs3580 p₁ + ∑ p ∈ cn, h.galoisLogCardDef p * (S p).b p₁ (ν.n p) ∧
      -(C * artinGaloisDef_1328 * R * Real.log (R * (1 + matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26) + W) / δ₀) ^ 2 + 10) ≤
        h_step_hyp_13548.CoreArithmeticNs3580 p₁ + B₃ - ∑ p ∈ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * (S p).b y₂ (ν.n p) +
          ∑ p ∈ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * (S p).b p₂ (ν.n p) := by
  obtain ⟨polynomialRingsDef_1176, hCF, h_card_eq_hyp_2⟩ := ConvexMeasureIncNs.matrix_linear_mem_lem (L := L)
  refine ⟨6 * polynomialRingsDef_1176 + 12, by positivity, ?_⟩
  intro h artinGaloisDef_1328 m0 hL c S ν h_step_hyp_13548 cn matrix_linear_prop_of_prime_lem_26 hdisj h_sum_hyp_34 h_le_hyp_532 h_le_hyp_2628 core_arithmetic_mem_lem_832 yp mvpolyPolyDef_1426 y₂ R B₁ B₂ B₃ δ₀ W hR hyp hyA hy₂ hpp h_step_hyp_53576 hp2
    hδ₀ h_step_hyp_47216 hW h_step_hyp_33326
  have hm := ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt
  have prop_fld_2202 : 0 ≤ artinGaloisDef_1328 := by linarith [hL.hundred]
  have hΘ : 0 ≤ matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26) := ArtinGaloisNs102.polynomial_rings_le_lem_10 S _
  obtain ⟨Θ, h_step_hyp_4054⟩ : ∃ Θ, Θ = matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26) := ⟨_, rfl⟩
  rw [← h_step_hyp_4054] at h_step_hyp_47216 hΘ ⊢
  have hA : 1 ≤ 1 + Θ + W := by linarith
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ, δ = δ₀ / (1 + Θ + W) := ⟨_, rfl⟩
  rw [← h_step_hyp_59250]
  have h_lt_hyp_178 : 0 < δ := by rw [h_step_hyp_59250]; exact div_pos hδ₀ (by linarith)
  have h_step_hyp_6622 : δ * (1 + Θ + W) = δ₀ := by rw [h_step_hyp_59250]; exact div_mul_cancel₀ δ₀ (by linarith)
  have h_le_hyp_10266 : δ ≤ δ₀ := by rw [h_step_hyp_59250]; exact div_le_self hδ₀.le hA
  have h_le_hyp_11598 : 20 * δ₀ ≤ 1 := by nlinarith
  have h_le_hyp_11754 : δ₀ * Θ ≤ 1 / 20 := by nlinarith
  have h4 : ∀ x : ℝ, x ≤ W → 4 * δ * (Θ + x) ≤ 4 * δ₀ := by
    intro x hx
    nlinarith [mul_le_mul_of_nonneg_left hx h_lt_hyp_178.le]
  have hℓ : 0 ≤ artinGaloisDef_1328 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by positivity
  have h_le_hyp_8414 : 0 ≤ polynomialRingsDef_1176 * (artinGaloisDef_1328 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2)) := by positivity
  obtain ⟨wittSubspaceDef_750, polynomial_rings_le_lem_80, AlgClosureLoc2, -, ad, am, ap, matrixSumDef_10⟩ := ConvexMeasureIncNs.sum_le_of_abs_lem_26 S hyp h_lt_hyp_178
  obtain ⟨yb, polynomial_rings_eq_lem_4016, bM, -, IsMvpolyPolyCardExistsPred10, mvpoly_poly_le_lem_86, bp, derivDef_20⟩ := ConvexMeasureIncNs.sum_le_of_abs_lem_26 S hyA h_lt_hyp_178
  have h_le_hyp_6084 := ConvexMeasureIncNs.log_le_lem_1364 ν hL.box h_lt_hyp_178 (by linarith only [hR, h_lt_hyp_178] : δ ≤ R + 2 * δ) polynomial_rings_le_lem_80 polynomial_rings_eq_lem_4016 AlgClosureLoc2 bM
  have linear_recurrence_exists_lem_8 : |(wittSubspaceDef_750 ⊞₂ yb).integrable_integral_eq_of_tendsto_lem| ≤ 4 * δ := by
    have am' := abs_le.1 am
    have h_eq_hyp_5298 := abs_le.1 mvpoly_poly_le_lem_86
    rw [FilteredRingGrading.convex_measure_eq_lem_1062]
    exact abs_le.2 ⟨by linarith only [am'.1, h_eq_hyp_5298.1], by linarith only [am'.2, h_eq_hyp_5298.2]⟩
  have artin_galois_prop_lem_1646 : dist (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 (wittSubspaceDef_750 ⊞₂ yb) = |(wittSubspaceDef_750 ⊞₂ yb).integrable_integral_eq_of_tendsto_lem| := ConvexMeasureNs64.abs_le_lem_2408 hm _
  have d1 : dist (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 (yp ⊞₂ mvpolyPolyDef_1426) ≤ 8 * δ := by
    have t1 := dist_triangle (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 (wittSubspaceDef_750 ⊞₂ yb) (yp ⊞₂ mvpolyPolyDef_1426)
    have t2 := convex_measure_eq_lem_7224 wittSubspaceDef_750 yb yp mvpolyPolyDef_1426
    linarith only [t1, t2, artin_galois_prop_lem_1646, linear_recurrence_exists_lem_8, ad, IsMvpolyPolyCardExistsPred10]
  have h_eq_hyp_7478 := ArtinGaloisNs102.artin_galois_eq_lem_6290 ν (wittSubspaceDef_750 ⊞₂ yb)
  have h_eq_hyp_8174 := matrixSumDef_10 ν
  have h_eq_hyp_840 := derivDef_20 ν
  rw [h_sum_hyp_34, ← h_step_hyp_4054] at h_eq_hyp_8174 h_eq_hyp_840
  have h_eq_hyp_7386 := ArtinGaloisNs102.sum_mem_lem_1648 ν yp
  have h_eq_hyp_5240 := ArtinGaloisNs102.sum_mem_lem_1648 ν mvpolyPolyDef_1426
  rw [h_sum_hyp_34] at h_eq_hyp_7386 h_eq_hyp_5240
  have Hyp := ArtinGaloisNs102.artin_galois_le_lem_3404 S (cn ∪ matrix_linear_prop_of_prime_lem_26) hyp hpp
  have h_eq_hyp_4488 := ArtinGaloisNs102.artin_galois_le_lem_3404 S (cn ∪ matrix_linear_prop_of_prime_lem_26) hyA h_step_hyp_53576
  rw [← h_step_hyp_4054] at Hyp h_eq_hyp_4488
  have hsplit : ∑ p ∈ cn ∪ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * ((S p).b yp (ν.n p) + (S p).b mvpolyPolyDef_1426 (ν.n p)) =
      ∑ p ∈ cn ∪ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * (S p).b yp (ν.n p) + ∑ p ∈ cn ∪ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * (S p).b mvpolyPolyDef_1426 (ν.n p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
  have val_fld_2826 := ArtinGaloisNs102.log_le_lem_184 (R' := R + 2 * δ) hR hδ₀ h_le_hyp_11598 hA (by linarith only [hR, h_lt_hyp_178])
    (by linarith only [hR, h_le_hyp_10266, h_le_hyp_11598])
  rw [← h_step_hyp_59250] at val_fld_2826
  have h_step_hyp_9682 := mul_le_mul_of_nonneg_left val_fld_2826 prop_fld_2202
  have det_ne_zero_lem_124 : ν.CoreArithmeticNs3580 (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 ≤ B₁ + B₂ -
      ∑ p ∈ cn ∪ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * ((S p).b yp (ν.n p) + (S p).b mvpolyPolyDef_1426 (ν.n p)) +
        ((6 * polynomialRingsDef_1176 + 12) * artinGaloisDef_1328 * R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 + 10) := by
    have t := h4 _ h_step_hyp_33326
    linarith only [h_eq_hyp_7478, h_le_hyp_6084, h_eq_hyp_8174, h_eq_hyp_840, t, h_eq_hyp_7386, h_eq_hyp_5240, Hyp, h_eq_hyp_4488, hsplit, h_step_hyp_9682, h_le_hyp_11754, h_le_hyp_11598, hℓ, h_le_hyp_8414]
  have r1 : h.IsRat (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 (2 * R + 8 * δ) (h.height_2 (wittSubspaceDef_750 ⊞₂ yb)) :=
    ConvexMeasureBasicNs2.mono (ConvexMeasureBasicNs2.matrix_linear_eq_lem_3254 (ConvexMeasureBasicNs2.abs_le_lem_2318 h.toExt polynomial_rings_le_lem_80 polynomial_rings_eq_lem_4016) (ConvexMeasureExactNs.box ⟨AlgClosureLoc2.2.1, AlgClosureLoc2.2.2⟩ ⟨bM.2.1, bM.2.2⟩))
      (by linarith only [linear_recurrence_exists_lem_8]) le_rfl
  have r2 : h.IsRat y₂ (2 * R + 8 * δ) B₃ := ConvexMeasureBasicNs2.mono hy₂ (by linarith only [hR, h_lt_hyp_178]) le_rfl
  obtain ⟨q, h_step_hyp_21458, artin_galois_le_lem_2522, -, core_arithmetic_eq_lem_23704, injDef_100, qp, h_step_hyp_62858⟩ := ConvexMeasureIncNs.sum_le_of_abs_lem_26 S r1 h_lt_hyp_178
  obtain ⟨z, IsMatrixLinearExistsPred640, IsMatrixLinearExistsPred624, -, sum_prop_of_coeff_lem, matrixMatrixDef_208, zp, deriv_norm_eq_zero_of_supp_lem⟩ := ConvexMeasureIncNs.sum_le_of_abs_lem_26 S r2 h_lt_hyp_178
  have h_le_hyp_6122 := ConvexMeasureIncNs.log_le_lem_1364 h_step_hyp_13548 hL.box h_lt_hyp_178 (by linarith only [hR, h_lt_hyp_178] : δ ≤ 2 * R + 8 * δ + 2 * δ) h_step_hyp_21458 IsMatrixLinearExistsPred640 artin_galois_le_lem_2522 IsMatrixLinearExistsPred624
  have h_abs_hyp_16 : |(q ⊞₂ z).integrable_integral_eq_of_tendsto_lem| ≤ 4 * δ := by
    have matrix_linear_eq_lem_4550 := abs_le.1 injDef_100
    have mvpoly_poly_exists_lem_132 := abs_le.1 matrixMatrixDef_208
    rw [FilteredRingGrading.convex_measure_eq_lem_1062]
    exact abs_le.2 ⟨by linarith only [matrix_linear_eq_lem_4550.1, mvpoly_poly_exists_lem_132.1], by linarith only [matrix_linear_eq_lem_4550.2, mvpoly_poly_exists_lem_132.2]⟩
  have matrix_linear_le_lem_338 : dist (q ⊞₂ z).matrix_linear_eq_lem_3254 (q ⊞₂ z) = |(q ⊞₂ z).integrable_integral_eq_of_tendsto_lem| := ConvexMeasureNs64.abs_le_lem_2408 hm _
  have d2 : dist (q ⊞₂ z).matrix_linear_eq_lem_3254 ((wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 ⊞₂ y₂) ≤ 8 * δ := by
    have t1 := dist_triangle (q ⊞₂ z).matrix_linear_eq_lem_3254 (q ⊞₂ z) ((wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 ⊞₂ y₂)
    have t2 := convex_measure_eq_lem_7224 q z (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 y₂
    linarith only [t1, t2, matrix_linear_le_lem_338, h_abs_hyp_16, core_arithmetic_eq_lem_23704, sum_prop_of_coeff_lem]
  have matrix_linear_le_lem_238 : h.IsRat (q ⊞₂ z).matrix_linear_eq_lem_3254 (4 * R + 24 * δ) (h.height_2 (q ⊞₂ z)) :=
    ConvexMeasureBasicNs2.mono (ConvexMeasureBasicNs2.matrix_linear_eq_lem_3254 (ConvexMeasureBasicNs2.abs_le_lem_2318 h.toExt h_step_hyp_21458 IsMatrixLinearExistsPred640) (ConvexMeasureExactNs.box ⟨artin_galois_le_lem_2522.2.1, artin_galois_le_lem_2522.2.2⟩ ⟨IsMatrixLinearExistsPred624.2.1, IsMatrixLinearExistsPred624.2.2⟩))
      (by linarith only [h_abs_hyp_16]) le_rfl
  have hpr : norm_integral_eq_of_measurable_lem (absDef_564 (q ⊞₂ z).matrix_linear_eq_lem_3254) ≤ 19 * δ₀ := by
    have e1 := ConvexMeasureNs1908.convex_measure_le_lem_900 (q ⊞₂ z).matrix_linear_eq_lem_3254 (q ⊞₂ z)
    have e2 := ConvexMeasureReductionNs.artin_galois_le_lem_116 h q z
    have matrix_linear_eq_lem_9940 := ConvexMeasureNs1908.convex_measure_le_lem_900 (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254 (wittSubspaceDef_750 ⊞₂ yb)
    have matrix_linear_eq_lem_662 := ConvexMeasureReductionNs.artin_galois_le_lem_116 h wittSubspaceDef_750 yb
    linarith only [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, artin_galois_prop_lem_1646, matrix_linear_le_lem_338, linear_recurrence_exists_lem_8, h_abs_hyp_16, qp, zp, ap, bp, hpp, h_step_hyp_53576, hp2, h_le_hyp_10266]
  have hfl : norm_integral_eq_of_measurable_lem (absDef_564 (q ⊞₂ z).matrix_linear_eq_lem_3254) * (1 + matrixLinearDef_20 S (cn ∪ matrix_linear_prop_of_prime_lem_26)) ≤ 1 := by
    rw [← h_step_hyp_4054]
    have t := mul_le_mul_of_nonneg_right hpr (by linarith only [hΘ] : (0 : ℝ) ≤ 1 + Θ)
    linarith only [t, h_step_hyp_47216]
  have fl := (h_card_eq_hyp_2 h artinGaloisDef_1328 m0 hL c S (cn ∪ matrix_linear_prop_of_prime_lem_26) (q ⊞₂ z).matrix_linear_eq_lem_3254 (4 * R + 24 * δ) _ matrix_linear_le_lem_238 (by linarith only [hR, h_lt_hyp_178]) hfl).1
  rw [← h_step_hyp_4054] at fl
  have hF := ArtinGaloisNs102.log_le_lem_262 (R₂ := 4 * R + 24 * δ) (W := W) hR hδ₀ h_le_hyp_11598 hΘ hW
    (by linarith only [hR, h_lt_hyp_178]) (by linarith only [hR, h_le_hyp_10266, h_le_hyp_11598])
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ polynomialRingsDef_1176 * artinGaloisDef_1328)
  have val_fld_1674 := ArtinGaloisNs102.log_le_lem_184 (R' := 2 * R + 8 * δ + 2 * δ) hR hδ₀ h_le_hyp_11598 hA
    (by linarith only [hR, h_lt_hyp_178]) (by linarith only [hR, h_le_hyp_10266, h_le_hyp_11598])
  rw [← h_step_hyp_59250] at val_fld_1674
  have h_step_hyp_42688 := mul_le_mul_of_nonneg_left val_fld_1674 prop_fld_2202
  have h_le_hyp_7042 : ∑ p ∈ cn ∪ matrix_linear_prop_of_prime_lem_26, h.galoisLogCardDef p * dist (h_step_hyp_13548.n p) Chain2.o ≤ W := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) h_step_hyp_33326
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [core_arithmetic_mem_lem_832 p hp, dist_self, mul_zero]
      exact mul_nonneg (ArtinGaloisNs102.prime_spectrum_log_le_lem_2 h p) dist_nonneg
    · rw [h_le_hyp_2628 p hp]
  have h_eq_hyp_3478 := h_step_hyp_62858 h_step_hyp_13548
  have h_eq_hyp_2640 := deriv_norm_eq_zero_of_supp_lem h_step_hyp_13548
  rw [h_le_hyp_532, ← h_step_hyp_4054] at h_eq_hyp_3478 h_eq_hyp_2640
  have h_eq_hyp_7370 := ArtinGaloisNs102.artin_galois_eq_lem_6290 h_step_hyp_13548 (q ⊞₂ z)
  have IsMatrixExistsPred166 := ArtinGaloisNs102.sum_mem_of_disjoint_lem_4 ν h_step_hyp_13548 hdisj h_le_hyp_532 h_le_hyp_2628 core_arithmetic_mem_lem_832 (q ⊞₂ z).matrix_linear_eq_lem_3254
  have h_eq_hyp_9502 := ArtinGaloisNs102.sum_mem_of_disjoint_lem_4 ν h_step_hyp_13548 hdisj h_le_hyp_532 h_le_hyp_2628 core_arithmetic_mem_lem_832 y₂
  have h_eq_hyp_4802 := ArtinGaloisNs102.artin_galois_le_lem_3404 S (cn ∪ matrix_linear_prop_of_prime_lem_26) hy₂ hp2
  rw [← h_step_hyp_4054] at h_eq_hyp_4802
  have IsComplexAnalyticExistsPred14 := ArtinGaloisNs102.sum_mem_of_disjoint_lem_4 ν h_step_hyp_13548 hdisj h_le_hyp_532 h_le_hyp_2628 core_arithmetic_mem_lem_832 (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254
  have h_eq_hyp_6490 := ArtinGaloisNs102.sum_mem_lem_1648 ν (wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254
  rw [h_sum_hyp_34, Finset.sum_union hdisj] at h_eq_hyp_6490
  refine ⟨(wittSubspaceDef_750 ⊞₂ yb).matrix_linear_eq_lem_3254, (q ⊞₂ z).matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm _, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm _, d1, d2, det_ne_zero_lem_124, ?_, ?_⟩
  · rw [IsComplexAnalyticExistsPred14, h_eq_hyp_6490]
    ring
  · have t := h4 _ h_le_hyp_7042
    linarith only [fl, hF', IsMatrixExistsPred166, h_eq_hyp_7370, h_le_hyp_6122, h_eq_hyp_3478, h_eq_hyp_2640, t, h_eq_hyp_9502, h_eq_hyp_4802, h_step_hyp_42688, hℓ, h_le_hyp_8414, h_le_hyp_11754, h_le_hyp_11598]

end ArtinDedekindLSeries
