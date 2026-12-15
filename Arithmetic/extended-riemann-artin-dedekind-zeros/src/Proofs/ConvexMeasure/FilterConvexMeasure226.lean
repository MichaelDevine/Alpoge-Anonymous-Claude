module
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Proofs.ConvexMeasure.ConvexMeasureNs822MatrixLinearEq

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

def convexMeasureDef_226 (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

private lemma convex_measure_eq_lem_1966 : convexMeasureDef_226 = ConvexMeasureNs822.matrix_linear_eq_lem_2540 := rfl

private lemma convex_measure_le_lem_4270 : A 0 = 2 / 5 ∧ A 1 = 2 / 5 ∧ A 2 = 1 / 5 := by
  simp [A]

private lemma convex_measure_le_lem_3386 (u : Fin 3) : 0 < A u ∧ A u ≤ 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := convex_measure_le_lem_4270
  fin_cases u <;> simp [h0, h1, h2] <;> norm_num

private lemma mvpoly_poly_eq_lem_994 (x : ℝ) (v : Fin 3) : ev x v = 1 + (∑ u, ⌊A u / x⌋ - ⌊A v / x⌋) := by
  unfold ev
  rw [← Finset.add_sum_erase Finset.univ (fun u => ⌊A u / x⌋) (Finset.mem_univ v)]
  ring

private lemma artin_galois_eventually_lem_14 (x : ℝ) :
    ev x 0 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 1 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 2 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(2 / 5 : ℝ) / x⌋ := by
  obtain ⟨h0, h1, h2⟩ := convex_measure_le_lem_4270
  refine ⟨?_, ?_, ?_⟩ <;> rw [mvpoly_poly_eq_lem_994, Fin.sum_univ_three, h0, h1, h2] <;> simp <;> ring

theorem sum_eq_lem_2438 (x : ℝ) : ∑ v, ev x v = 2 * ∑ v, ⌊A v / x⌋ + 3 := by
  simp only [mvpoly_poly_eq_lem_994, Fin.sum_univ_three]
  ring

theorem sum_ne_lem_16 (x : ℝ) : Odd (∑ v, ev x v) := by
  rw [sum_eq_lem_2438]
  exact ⟨∑ v, ⌊A v / x⌋ + 1, by ring⟩

theorem sum_lt_lem_22 {x : ℝ} (hx : 0 < x) {v v' : Fin 3} (h : v ≠ v') :
    ∑ u, ⌊A u / x⌋ + 1 < ev x v + ev x v' := by
  have hnn : ∀ u, 0 ≤ ⌊A u / x⌋ := fun u =>
    Int.floor_nonneg.mpr (div_nonneg (convex_measure_le_lem_3386 u).1.le hx.le)
  have h_step_hyp_18170 : ⌊A v / x⌋ + ⌊A v' / x⌋ ≤ ∑ u, ⌊A u / x⌋ := by
    rw [← Finset.sum_pair (f := fun u => ⌊A u / x⌋) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
  rw [mvpoly_poly_eq_lem_994, mvpoly_poly_eq_lem_994]
  linarith

theorem convex_measure_le_lem_2382 (x : ℝ) : 0 ≤ PolynomialRingsNs64 x := by
  unfold PolynomialRingsNs64
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem abs_sum_le_lem_10 {x : ℝ} (hx : 0 ≤ x) : PolynomialRingsNs64 x ≤ x / 2 := by
  unfold PolynomialRingsNs64
  have hs : 0 ≤ ∑ v, |polynomial_rings_exists_lem_10 v - (ev x v : ℝ) * x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : max 0 (x - ∑ v, |polynomial_rings_exists_lem_10 v - (ev x v : ℝ) * x|) ≤ x := max_le hx (by linarith)
  linarith

private lemma convex_measure_eq_zero_lem_10 {x : ℝ} (hx : 2 / 5 < x) (u : Fin 3) : ⌊A u / x⌋ = 0 := by
  obtain ⟨h0, h1⟩ := convex_measure_le_lem_3386 u
  exact Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem abs_lt_lem_534 {x : ℝ} (hx : 2 / 5 < x) (v : Fin 3) : ev x v = 1 := by
  rw [mvpoly_poly_eq_lem_994]
  simp [convex_measure_eq_zero_lem_10 hx]

private lemma abs_eq_lem_594 {x : ℝ} (hx : 2 / 5 < x) :
    PolynomialRingsNs64 x = max 0 (x - (2 * |3 / 5 - x| + |4 / 5 - x|)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := convex_measure_le_lem_4270
  unfold PolynomialRingsNs64
  simp only [Fin.sum_univ_three, abs_lt_lem_534 hx, polynomial_rings_exists_lem_10, h0, h1, h2]
  norm_num
  ring_nf

theorem convex_measure_eq_zero_lem_494 {x : ℝ} (hx : 1 ≤ x) : PolynomialRingsNs64 x = 0 := by
  rw [abs_eq_lem_594 (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (by linarith)]
  simp

theorem convex_measure_eq_zero_lem_488 {x : ℝ} (h₁ : 2 / 5 < x) (h₂ : x ≤ 1 / 2) : PolynomialRingsNs64 x = 0 := by
  rw [abs_eq_lem_594 h₁, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith)]
  simp

theorem convex_measure_lt_lem_68 {x : ℝ} (hx : 2 / 5 < x) (h : 0 < PolynomialRingsNs64 x) : 1 / 2 < x ∧ x < 1 := by
  constructor
  · by_contra h'
    rw [convex_measure_eq_zero_lem_488 hx (not_lt.mp h')] at h
    exact lt_irrefl _ h
  · by_contra h'
    rw [convex_measure_eq_zero_lem_494 (not_lt.mp h')] at h
    exact lt_irrefl _ h

private lemma convex_measure_eq_lem_4076 (y : ℝ) : ⌊y⌋ = ⌊2 * y⌋ / 2 := by
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have witt_subspace_eq_lem_336 : 2 * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have core_arithmetic_exists_lem_182 : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have r1 : ((2 * (⌊2 * y⌋ / 2) : ℤ) : ℝ) ≤ ⌊2 * y⌋ := by exact_mod_cast witt_subspace_eq_lem_336
  have r2 : ((⌊2 * y⌋ : ℤ) : ℝ) ≤ ((2 * (⌊2 * y⌋ / 2) + 1 : ℤ) : ℝ) := by exact_mod_cast core_arithmetic_exists_lem_182
  push_cast at r1 r2
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem ncard_le_lem_26 {ε : ℝ} (hε : 0 < ε) :
    ((fun x => ev x) '' Set.Ioc ε 1).Finite ∧
      ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ 10 / ε := by
  set M : ℤ := ⌊(2 / 5 : ℝ) / ε⌋ with hM
  set g : ℤ → Fin 3 → ℤ := fun a => ![1 + a + a / 2, 1 + a + a / 2, 1 + a + a] with hg
  have hsub : (fun x => ev x) '' Set.Ioc ε 1 ⊆ (((Finset.Icc 0 M).image g : Finset _) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hε.trans hx.1
    rw [Finset.coe_image]
    refine ⟨⌊(2 / 5 : ℝ) / x⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Int.floor_nonneg.mpr (by positivity)
    · exact Int.floor_mono (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · obtain ⟨e0, e1, e2⟩ := artin_galois_eventually_lem_14 x
      have hb : ⌊(1 / 5 : ℝ) / x⌋ = ⌊(2 / 5 : ℝ) / x⌋ / 2 := by
        rw [convex_measure_eq_lem_4076 ((1 / 5 : ℝ) / x), show 2 * ((1 / 5 : ℝ) / x) = (2 / 5) / x by ring]
      rw [hb] at e0 e1
      funext v
      fin_cases v <;> simp [hg, e0, e1, e2]
  have hfin := ((Finset.Icc 0 M).image g).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · have hc := ((Set.ncard_le_ncard hsub hfin).trans (le_of_eq (Set.ncard_coe_finset _))).trans
      Finset.card_image_le
    rw [Int.card_Icc, sub_zero] at hc
    have prop_fld_1538 : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have h_step_hyp_39898 : (M : ℝ) ≤ (2 / 5) / ε := Int.floor_le _
    have hcast : (((M + 1).toNat : ℕ) : ℝ) = M + 1 := by
      have := Int.toNat_of_nonneg (show 0 ≤ M + 1 by omega)
      exact_mod_cast this
    have hc' : ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ (((M + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hcast] at hc'
    have h_step_hyp_48100 : (2 / 5) / ε + 1 ≤ 10 / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  · rw [Set.Ioc_eq_empty (not_lt.mpr h1), Set.image_empty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity

theorem convex_measure_eq_lem_1248 {x : ℝ} (hx : 0 < x) :
    PolynomialRingsNs64 x = x * (2 * convexMeasureDef_226 (2 * (1 / (5 * x))) + convexMeasureDef_226 (1 / (5 * x)) + convexMeasureDef_226 (5 * (1 / (5 * x))) -
      2 * convexMeasureDef_226 (3 * (1 / (5 * x))) - convexMeasureDef_226 (4 * (1 / (5 * x)))) := by
  set y := 1 / (5 * x) with hy
  have ha : (2 / 5 : ℝ) / x = 2 * y := by rw [hy]; field_simp
  have hb : (1 / 5 : ℝ) / x = y := by rw [hy]; field_simp
  have key : ∀ c m : ℝ, |c - m * x| = x * |c * (5 * y) - m| := by
    intro c m
    rw [show c - m * x = x * (c * (5 * y) - m) by rw [hy]; field_simp, abs_mul,
      abs_of_pos hx]
  have fac : ∀ p q r : ℝ,
      max 0 (x - (x * p + x * q + x * r)) / 2 = x * (max 0 (1 - p - q - r) / 2) := by
    intro p q r
    have h := mul_max_of_nonneg (0 : ℝ) (1 - p - q - r) hx.le
    rw [mul_zero] at h
    rw [show x - (x * p + x * q + x * r) = x * (1 - p - q - r) by ring, ← h]
    ring
  obtain ⟨e0, e1, e2⟩ := artin_galois_eventually_lem_14 x
  obtain ⟨h0, h1, h2⟩ := convex_measure_le_lem_4270
  rw [convex_measure_eq_lem_1966, ← ConvexMeasureNs822.abs_eq_lem_1214 y]
  unfold PolynomialRingsNs64
  simp only [Fin.sum_univ_three, e0, e1, e2, polynomial_rings_exists_lem_10, h0, h1, h2, ha, hb, key, fac]
  congr 3
  push_cast
  ring_nf

private def convexMeasureDef_438 (x : ℝ) : ℝ :=
  2 * convexMeasureDef_226 (2 * (1 / (5 * x))) + convexMeasureDef_226 (1 / (5 * x)) + convexMeasureDef_226 (5 * (1 / (5 * x))) -
    2 * convexMeasureDef_226 (3 * (1 / (5 * x))) - convexMeasureDef_226 (4 * (1 / (5 * x)))

private lemma convex_measure_eq_zero_lem_324 : convexMeasureDef_226 0 = 0 := by
  simp [convexMeasureDef_226]

private lemma abs_eq_lem_84 {x : ℝ} (hx : 0 ≤ x) : PolynomialRingsNs64 x / x = convexMeasureDef_438 x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [convexMeasureDef_438, convex_measure_eq_zero_lem_324]
  · rw [convex_measure_eq_lem_1248 h, convexMeasureDef_438]
    field_simp

private lemma convex_measure_eq_lem_6920 : convexMeasureDef_438 = fun x => 2 * ConvexMeasureNs822.matrix_linear_eq_lem_2540 (2 / 5 / x) + ConvexMeasureNs822.matrix_linear_eq_lem_2540 (1 / 5 / x) +
    ConvexMeasureNs822.matrix_linear_eq_lem_2540 (1 / x) - 2 * ConvexMeasureNs822.matrix_linear_eq_lem_2540 (3 / 5 / x) - ConvexMeasureNs822.matrix_linear_eq_lem_2540 (4 / 5 / x) := by
  funext x
  unfold convexMeasureDef_438
  rw [convex_measure_eq_lem_1966, show 2 * (1 / (5 * x)) = 2 / 5 / x by ring, show 5 * (1 / (5 * x)) = 1 / x by ring,
    show 3 * (1 / (5 * x)) = 3 / 5 / x by ring, show 4 * (1 / (5 * x)) = 4 / 5 / x by ring,
    show 1 / (5 * x) = 1 / 5 / x by ring]

private lemma integrable_integral_eq_lem_24 (a b : ℝ) : IntervalIntegrable convexMeasureDef_438 volume a b := by
  rw [convex_measure_eq_lem_6920]
  exact (((((ConvexMeasureNs822.integrable_measurable_eq_lem _ a b).const_mul 2).add (ConvexMeasureNs822.integrable_measurable_eq_lem _ a b)).add (ConvexMeasureNs822.integrable_measurable_eq_lem _ a b)).sub
    ((ConvexMeasureNs822.integrable_measurable_eq_lem _ a b).const_mul 2)).sub (ConvexMeasureNs822.integrable_measurable_eq_lem _ a b)

private lemma integral_lt_lem_8 : ∫ x in (0 : ℝ)..1, convexMeasureDef_438 x = artinGaloisDef_1432 := by
  rw [convex_measure_eq_lem_6920]
  simp only
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [ConvexMeasureNs822.log_integral_eq_lem (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num),
      ConvexMeasureNs822.log_integral_eq_lem (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num),
      ConvexMeasureNs822.log_integral_eq_lem (by norm_num : (0 : ℝ) < 1) le_rfl,
      ConvexMeasureNs822.log_integral_eq_lem (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num),
      ConvexMeasureNs822.log_integral_eq_lem (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)]
    obtain ⟨h0, h1, h2⟩ := convex_measure_le_lem_4270
    simp only [artinGaloisDef_1432, polynomial_rings_exists_lem_10, Fin.sum_univ_three, h0, h1, h2, Real.log_one]
    norm_num
    ring
  all_goals first
    | exact ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _
    | exact (ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _).const_mul 2
    | exact (((ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _).const_mul 2).add (ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _)).add (ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _)
    | exact ((((ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _).const_mul 2).add (ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _)).add (ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _)).sub
        ((ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _).const_mul 2)
    | exact ((ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _).const_mul 2).add (ConvexMeasureNs822.integrable_measurable_eq_lem _ _ _)

theorem integral_le_lem_132 {ε : ℝ} (hε : 0 < ε) : artinGaloisDef_1432 - ε ≤ ∫ x in Set.Ioc ε 1, PolynomialRingsNs64 x / x := by
  have matrix_linear_le_lem_662 : (0 : ℝ) ≤ 1 := zero_le_one
  have hfe : Set.EqOn (fun x => PolynomialRingsNs64 x / x) convexMeasureDef_438 (Set.uIcc 0 1) := fun x hx => by
    rw [Set.uIcc_of_le matrix_linear_le_lem_662] at hx
    exact abs_eq_lem_84 hx.1
  have hI : ∫ x in (0 : ℝ)..1, PolynomialRingsNs64 x / x = artinGaloisDef_1432 := by
    rw [intervalIntegral.integral_congr hfe, integral_lt_lem_8]
  have hint : IntervalIntegrable (fun x => PolynomialRingsNs64 x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le matrix_linear_le_lem_662]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le matrix_linear_le_lem_662).mp (integrable_integral_eq_lem_24 0 1)).congr_fun
      (fun x hx => (abs_eq_lem_84 hx.1.le).symm) measurableSet_Ioc
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ x : ℝ, 0 ≤ x → PolynomialRingsNs64 x / x ≤ 1 / 2 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · subst h
      simp
    · rw [div_le_iff₀ h]
      linarith [abs_sum_le_lem_10 h.le]
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ PolynomialRingsNs64 x / x := fun x hx => div_nonneg (convex_measure_le_lem_2382 x) hx
  rcases lt_or_ge ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1.le]
    have h_step_hyp_37180 : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le matrix_linear_le_lem_662]
      exact ⟨hε.le, h1.le⟩
    have matrix_linear_eq_zero_lem_1390 := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h_step_hyp_37180)
    have hi1 := hint.mono_set (Set.uIcc_subset_uIcc h_step_hyp_37180 Set.right_mem_uIcc)
    have matrix_linear_le_lem_250 := intervalIntegral.integral_add_adjacent_intervals matrix_linear_eq_zero_lem_1390 hi1
    have htail : ∫ x in (0 : ℝ)..ε, PolynomialRingsNs64 x / x ≤ ε / 2 := by
      have := intervalIntegral.integral_mono_on hε.le matrix_linear_eq_zero_lem_1390 intervalIntegrable_const
        (fun x hx => supp_coeff_le_of_mvpoly_poly_lem_80 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith
  · have hz : 0 ≤ ∫ x in Set.Ioc ε 1, PolynomialRingsNs64 x / x :=
      setIntegral_nonneg measurableSet_Ioc (fun x hx => hnn x (by linarith [hx.1]))
    have hg : artinGaloisDef_1432 ≤ 1 / 2 := by
      have := intervalIntegral.integral_mono_on matrix_linear_le_lem_662 hint intervalIntegrable_const
        (fun x hx => supp_coeff_le_of_mvpoly_poly_lem_80 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith

end ArtinDedekindLSeries.Filter
