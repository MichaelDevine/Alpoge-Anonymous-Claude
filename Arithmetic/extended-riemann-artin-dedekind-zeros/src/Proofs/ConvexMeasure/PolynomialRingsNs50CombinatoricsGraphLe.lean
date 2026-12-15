module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGaloisLePart3
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

theorem combinatorics_graph_le_of_prime_lem_58 (P : Nat.Primes) (a b : w.A.M.F) :
    tensorLiouvilleDef_126 a b ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P a) (w.A.primeDef_126 P b) := by
  have h1 := abs_le_lem_16 a b
  have h2 := abs_le_lem_16 (w.A.primeDef_126 P a) (w.A.primeDef_126 P b)
  rw [MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584] at h2
  have h3 := w.core_arithmetic_le_of_prime_lem_46 P a b
  have h4 := dist_nonneg (x := w.A.primeDef_126 P a) (y := w.A.primeDef_126 P b)
  nlinarith

theorem convex_measure_le_of_prime_zmod_lem_8 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ξ η : ℕ → ℝ → ℝ≥0} (hξ : ConvexMeasureNs1910 n ξ)
    (hη : ConvexMeasureNs1910 n η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E)
    {Γ : Type} {V : towerBound → Γ} (hV : Loc V) :
    tensorLiouvilleDef_126 (w.cone_2 P n ξ E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) ≤ tensorLiouvilleDef_126 (w.cone_2 P n η E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) := by
  unfold CombinatoricsGraphNs232.cone_2
  rw [dif_pos h7, dif_pos h7, ← (w.core P).convex_measure_iff_lem_276 hV, ((w.core P).convex_measure_eq_lem_6734 _ _).1,
    ((w.core P).convex_measure_eq_lem_6734 _ _).1]
  exact convex_measure_le_of_zmod_lem_126 (w.sys P h7) hξ hη hle hE hV

theorem zmod_prop_of_prime_lem_14 {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := prime_exists_lem_16 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have prod_prop_lem := J.hat
  have hτ := sc.core_arithmetic_lt_lem_244
  rw [div_le_iff₀ hq]
  have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_hyp_3346
  push_cast at h_mem_hyp_3346 ⊢
  nlinarith

theorem convex_measure_le_of_zmod_lem_90 {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {ξ η : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q ξ)
    (J' : w.ConvexMeasureNs1206 sc q η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {Γ : Type}
    {V : towerBound → Γ} (hV : Loc V) (val_fld_5230 : H V ≤ sc.T) :
    tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ≤ tensorLiouvilleDef_126 (J'.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) + 1000 * sc.e * sc.T := by
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_ideal_eq_hyp_18 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT h_step_hyp_47444
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.prop_fld_1558
  obtain ⟨t, h_step_hyp_29808⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_step_hyp_29808] at hΛ
  have h_le_hyp_7066 : t * sc.e = sc.G := by rw [h_step_hyp_29808, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_step_hyp_29808, le_div_iff₀ he]; linarith only [he1, hG]
  have h_le_hyp_1668 : sc.G ≤ t := by
    rw [h_step_hyp_29808, le_div_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left he1 (by linarith : (0 : ℝ) ≤ sc.G)
    linarith only [h1, hG]
  have matrix_linear_exists_lem_1318 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have polynomial_rings_le_lem_24 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg matrix_linear_exists_lem_1318.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have h_step_hyp_3462 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_le_hyp_3612 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_sum_hyp_338 : 1 ≤ √sc.T := by nlinarith only [h_step_hyp_3462, h_le_hyp_3612, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_sum_hyp_338, h_le_hyp_3612, h_step_hyp_3462]
  set f := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V with h_step_hyp_3754
  have h_step_hyp_45112 : norm_integral_eq_of_measurable_lem f ^ 2 = H V := convex_measure_eq_lem_5852 hV
  have matrix_linear_prop_lem_2316 : 0 ≤ norm_integral_eq_of_measurable_lem f := convex_measure_eq_zero_lem_728 f
  have submodule_le_lem_172 : norm_integral_eq_of_measurable_lem f ≤ √sc.T := by nlinarith only [h_step_hyp_45112, val_fld_5230, h_step_hyp_3462, matrix_linear_prop_lem_2316, h_le_hyp_3612]
  have hf : w.ConvexMeasureNs14 f (10 * √sc.T ^ 2 / sc.e) (2000 * (√sc.T + 1)) sc.e :=
    artin_galois_prop_lem_1498 w hV h_sum_hyp_338 he (by linarith) (by rw [h_step_hyp_3462]; exact val_fld_5230)
  have hx' : w.ConvexMeasureNs14 (J'.Y X) sc.G sc.G sc.e := J'.approx X hX
  have h_step_hyp_45944 : norm_integral_eq_of_measurable_lem (J'.Y X) ≤ 2 * √sc.T := J'.abs_le_lem_2132 w hX
  obtain ⟨δ, h_step_hyp_17576⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_hyp_17576]; positivity
  have hS1 : sc.G + 2 * δ ≤ 12 * t := by rw [h_step_hyp_17576]; linarith
  have h_tendsto_hyp_58 : sc.T / sc.e ≤ t := by rw [h_step_hyp_29808]; exact div_le_div_of_nonneg_right h_step_hyp_47444 he.le
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * δ ≤ 12 * t := by
    have h_step_hyp_48100 : 10 * √sc.T ^ 2 / sc.e = 10 * (sc.T / sc.e) := by rw [h_step_hyp_3462]; ring
    rw [h_step_hyp_48100, h_step_hyp_17576]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hm⟩ := w.card_le_lem_90 hx' hf hδ hS1 hS2
  obtain ⟨K, h_step_hyp_22068⟩ : ∃ K, K = sc.e ^ 2 / (8 * (12 * t)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [h_step_hyp_22068]; positivity
  have hSK : 8 * (12 * t) * K = sc.e ^ 2 := by rw [h_step_hyp_22068]; field_simp
  have hq : 2 * (12 * t) / δ ≤ 2400 * t ^ 2 := by
    have h1 : 2400 * t ^ 2 * δ = 24 * t * sc.G := by rw [h_step_hyp_17576, ← h_le_hyp_7066]; ring
    rw [div_le_iff₀ hδ, h1]; nlinarith only [matrix_linear_exists_lem_1318, hG]
  have hH : sc.G + 2000 * (√sc.T + 1) + 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 2000 * (12 * t) * (2400 * t ^ 2) = 57600000 * t ^ 3 := by ring
    linarith only [h1, h2, hsq, h_step_hyp_47444, h_le_hyp_1668, polynomial_rings_le_lem_24, matrix_linear_exists_lem_1318, ht]
  have h_step_hyp_13734 : 1 ≤ K * t ^ 4 := by
    have h1 : K * t ^ 4 = sc.G ^ 2 * t / 96 := by rw [h_step_hyp_22068, ← h_le_hyp_7066]; field_simp; ring
    have val_fld_4718 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by nlinarith only [hG]
    rw [h1, le_div_iff₀ (by norm_num)]; nlinarith only [val_fld_4718, ht]
  have h_step_hyp_34028 := artin_galois_le_lem_3674 ht (by norm_num) hH h_step_hyp_13734 hΛ
  have h_step_hyp_56812 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (J.names X hX) (J'.names X hX)) (hm sc.ω K hK)
  obtain ⟨P, hP, ⟨h_mem_hyp_1250, h_eq_hyp_5554⟩, -, hd⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω h_step_hyp_56812 (by linarith)
  rw [hSK] at hd
  obtain ⟨E, hE⟩ := zmod_prop_of_prime_lem_14 w J hX hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  set IsCombinatoricsGraphLePred42 := IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V with h_step_hyp_36788
  have hrf : w.A.primeDef_126 P f = IsCombinatoricsGraphLePred42 := convex_measure_eq_lem_3152 P hV
  have h_step_hyp_49560 : norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 = norm_integral_eq_of_measurable_lem f := by rw [← hrf, MatrixLinearNs110.convex_measure_eq_lem_3584]
  have hx := h_mem_hyp_1250 E hE
  have h_mem_hyp_3492 := h_eq_hyp_5554 E hE
  have s1 : tensorLiouvilleDef_126 (J.Y X) f ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P (J.Y X)) IsCombinatoricsGraphLePred42 := by
    rw [← hrf]; exact combinatorics_graph_le_of_prime_lem_58 w P _ _
  have s2 : tensorLiouvilleDef_126 (w.A.primeDef_126 P (J.Y X)) IsCombinatoricsGraphLePred42 ≤ tensorLiouvilleDef_126 (w.cone_2 P sc.n ξ E) IsCombinatoricsGraphLePred42 + norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 * sc.e := by
    have h1 := convex_measure_le_lem_66 IsCombinatoricsGraphLePred42 (w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n ξ E)
    rw [convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42, convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (convex_measure_eq_zero_lem_728 IsCombinatoricsGraphLePred42)
    linarith only [h1, h2]
  have witt_subspace_eq_lem_2272 := convex_measure_le_of_prime_zmod_lem_8 w P h7 J.convex_measure_eq_lem_2594 J'.convex_measure_eq_lem_2594 hle hE.deriv_norm_eventually_lem hV
  have witt_subspace_eq_lem_3180 : tensorLiouvilleDef_126 (w.cone_2 P sc.n η E) IsCombinatoricsGraphLePred42 ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 * sc.e := by
    have h1 := convex_measure_le_lem_66 IsCombinatoricsGraphLePred42 (w.cone_2 P sc.n η E) (w.A.primeDef_126 P (J'.Y X))
    rw [convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42, convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42, dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h_mem_hyp_3492 (convex_measure_eq_zero_lem_728 IsCombinatoricsGraphLePred42)
    linarith only [h1, h2]
  have h_step_hyp_59334 : dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P (J'.Y X)) ≤ sc.e + 2 * δ :=
    (w.core_arithmetic_le_of_prime_lem_46 P y _).trans hy
  have h_ne_zero_hyp_1034 : dist (w.A.primeDef_126 P z) IsCombinatoricsGraphLePred42 ≤ sc.e + 2 * δ := by
    rw [← hrf]; exact (w.core_arithmetic_le_of_prime_lem_46 P z f).trans hz
  have h_step_hyp_14416 : dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) ≤
      dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 2 * (sc.e + 2 * δ) := by
    have h1 := dist_triangle4 (w.A.primeDef_126 P y) (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 (w.A.primeDef_126 P z)
    rw [dist_comm IsCombinatoricsGraphLePred42] at h1
    linarith
  have hD0 : 0 ≤ dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 2 * (sc.e + 2 * δ) + sc.e := by
    have h0 : 0 ≤ dist y z := dist_nonneg
    have h1 : 0 ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) := dist_nonneg
    have h2 : dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) ^ 2 ≤
        (dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 2 * (sc.e + 2 * δ)) ^ 2 := pow_le_pow_left₀ h1 h_step_hyp_14416 2
    have hc0 : 0 ≤ dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 2 * (sc.e + 2 * δ) := by linarith only [hD0, he, hδ]
    have hc : (dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 2 * (sc.e + 2 * δ)) ^ 2 + sc.e ^ 2 ≤
        (dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      nlinarith only [mul_nonneg hc0 he.le]
    have h3 : dist y z ^ 2 ≤ (dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      linarith only [hd, h2, hc]
    nlinarith only [h3, h0, hc0, he]
  have hdx : dist (J'.Y X) f ≤ dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 + 6 * sc.e := by
    have h1 := dist_triangle4 (J'.Y X) y z f
    rw [dist_comm (J'.Y X) y] at h1
    rw [h_step_hyp_17576] at hy hz hyz
    linarith only [h1, hy, hz, hyz, he]
  have h_le_hyp_4568 : dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 ≤ dist (J'.Y X) f := by
    rw [← hrf]; exact w.core_arithmetic_le_of_prime_lem_46 P _ _
  have hdn : dist (J'.Y X) f ≤ 3 * √sc.T := by
    have h1 := dist_triangle (J'.Y X) 0 f
    have h2 : norm_integral_eq_of_measurable_lem (J'.Y X) = dist (J'.Y X) 0 := rfl
    have h3 : norm_integral_eq_of_measurable_lem f = dist f 0 := rfl
    rw [dist_comm 0 f] at h1
    linarith only [h1, h2, h3, h_step_hyp_45944, submodule_le_lem_172]
  have hI1 : 2 * tensorLiouvilleDef_126 (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 =
      norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2 + norm_integral_eq_of_measurable_lem f ^ 2 - dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 ^ 2 := by
    have h1 := abs_le_lem_16 (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584, h_step_hyp_49560] at h1
    linarith
  have hI2 : 2 * tensorLiouvilleDef_126 (J'.Y X) f = norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2 + norm_integral_eq_of_measurable_lem f ^ 2 - dist (J'.Y X) f ^ 2 := by
    have h1 := abs_le_lem_16 (J'.Y X) f
    linarith
  have mvpoly_poly_tot_deg_le_lem_206 : (dist (J'.Y X) f - dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42) *
      (dist (J'.Y X) f + dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42) ≤ 6 * sc.e * (6 * √sc.T) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h_step_hyp_60150 : (dist (J'.Y X) f - dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42) *
      (dist (J'.Y X) f + dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42) =
        dist (J'.Y X) f ^ 2 - dist (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 ^ 2 := by ring
  have witt_subspace_le_lem_560 : tensorLiouvilleDef_126 (w.A.primeDef_126 P (J'.Y X)) IsCombinatoricsGraphLePred42 ≤ tensorLiouvilleDef_126 (J'.Y X) f + 18 * sc.e * √sc.T := by
    linarith only [hI1, hI2, mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_60150]
  have hfe : norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 * sc.e ≤ √sc.T * sc.e := by rw [h_step_hyp_49560]; exact mul_le_mul_of_nonneg_right submodule_le_lem_172 he.le
  have h_step_hyp_45116 : √sc.T * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hsq he.le
  have h_le_hyp_5862 : 0 ≤ sc.T * sc.e := mul_nonneg (by linarith) he.le
  linarith only [s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, hfe, h_step_hyp_45116, h_le_hyp_5862]

end ArtinDedekindLSeries.PolynomialRingsNs50
