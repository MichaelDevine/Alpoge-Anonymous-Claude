module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1002ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs626

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a b : ℕ → ℝ → ℝ≥0}

theorem convex_measure_le_lem_4238 (hT : IsTendstoEqPred20 sc) : 1000 / sc.T ≤ tendstoDef sc 1 := by
  have core_arithmetic_eq_lem_23628 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) core_arithmetic_eq_lem_23628
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_lt_hyp_1728 _
  have h_step_hyp_98 : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have h_sum_hyp_8 : tendstoDef sc 1 = u⁻¹ := by
    unfold tendstoDef; rw [pow_one, Real.rpow_neg h_lt_hyp_1728.le, ← hu]
  have h_le_hyp_13306 : 100 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_step_hyp_98] at core_arithmetic_eq_lem_23628
    norm_num at hlt core_arithmetic_eq_lem_23628
    linarith
  rw [h_sum_hyp_8, h_step_hyp_98, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem convex_measure_le_lem_678 (hT : IsTendstoEqPred20 sc) {τ₀ : ℝ} (h_le_hyp_10232 : 0 ≤ τ₀) (h_le_hyp_4908 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹) :
    coreArithmeticDef_620 τ₀ sc.T ≤ 4 / sc.T := by
  have h_step_hyp_54196 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_1524 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hx : (0 : ℝ) < 2 / sc.T := by positivity
  have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_le_hyp_7894 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
  have h_eq_hyp_1090 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 val_fld_1524.le
  have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_4908 val_fld_1524.le
    rwa [mul_assoc, inv_mul_cancel₀ val_fld_1524.ne', mul_one] at this
  have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_le_hyp_10232
    have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
    rw [e1]; linarith
  have hb := ConvexMeasureNs1002.convex_measure_le_lem_2816 h_le_hyp_10232 hx hx1 (by rw [h_le_hyp_7894]; linarith) hL
  unfold coreArithmeticDef_620
  rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
  exact Real.sqrt_le_sqrt hb

theorem convex_measure_le_of_zmod_lem_110 (hT : IsTendstoEqPred20 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : towerBound → ZMod q}
    {Y' : towerBound → ZMod q'} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 24 * sc.e + 16 / sc.T := by
  obtain ⟨hX, hY, h_step_hyp_136⟩ := convex_measure_iff_lem_102.1 hXY
  have hX' : MatrixLinearNs1134 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) :=
    (Indep.wittSubspaceDef_454 hX h_step_hyp_136 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_54196 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.zmod_ne_lem_36
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_23164 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have val_fld_1524 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have h_step_hyp_62604 : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442, inv_mul_eq_div, le_div_iff₀ val_fld_1524]; exact hq
  have h_le_hyp_15046 : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.prop_fld_2020
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have h_eq_hyp_1090 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 val_fld_1524.le
  obtain ⟨τ₀, h_step_hyp_15398⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have h_le_hyp_10232 : 0 ≤ τ₀ := by rw [h_step_hyp_15398]; positivity
  have h_le_hyp_4908 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [h_step_hyp_15398]; linarith
  have h_step_hyp_8504 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans h_le_hyp_13692 (le_self_pow₀ (by linarith) (by norm_num)))
  have h_le_hyp_230 : τ₀ ≤ 1 / 2 := by linarith
  have h_step_hyp_30140 : coreArithmeticDef_620 τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h_le_hyp_7894 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_4908 val_fld_1524.le
      rwa [mul_assoc, inv_mul_cancel₀ val_fld_1524.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_le_hyp_10232
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := ConvexMeasureNs1002.convex_measure_le_lem_2816 h_le_hyp_10232 hx hx1 (by rw [h_le_hyp_7894]; linarith) hL
    unfold coreArithmeticDef_620
    rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hb
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
        (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y')) ≤ 4 * sc.e + 4 * coreArithmeticDef_620 τ₀ sc.T := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    have n₃ : sc.ω.ConvexMeasureNs2124 sc.e _ := J'.names Y' hY
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂) n₃)
      (by linarith) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_hyp_10786 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_hyp_49020) (Nat.cast_nonneg _)).trans sc.log_le_fld_60
    obtain ⟨E, h_zmod_hyp_14, h_step_hyp_336, hE, h_step_hyp_43178, hsum⟩ := zmod_ne_lem_20 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_step_hyp_57612, h_step_hyp_34078, h_lt_hyp_2190⟩ := convex_measure_iff_lem_102.1 h_step_hyp_336
    have matrix_linear_iff_lem_194 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; push_cast; linarith only [h_mem_hyp_3346, J.hat]
    have h_le_hyp_1382 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_hyp_23164]; push_cast; linarith only [h_mem_hyp_3346, J'.hat]
    have h_step_hyp_8642 : MatrixLinearNs1134 fun ω => E ω + h_zmod_hyp_14 ω := (Indep.wittSubspaceDef_454 h_step_hyp_34078 h_lt_hyp_2190.symm fun c => Equiv.addLeft c).1
    obtain ⟨E₁, h_step_hyp_23638⟩ := J.zmod_prop_of_prime_lem_20 w hX' P hP
    have hpr := ConvexMeasureNs634.convex_measure_eq_zero_lem_774 h_step_hyp_23638 (⟨h_step_hyp_8642, hsum⟩ : ConvexMeasureNs634 _ (fun ω => E ω + h_zmod_hyp_14 ω) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))))
    have hc := w.convex_measure_le_of_log_prime_lem P J.convex_measure_eq_lem_2594 J.le_one h_step_hyp_23638.deriv_norm_eventually_lem h_step_hyp_8642 (τ₀ := τ₀)
      (hpr.trans (by rw [h_step_hyp_15398]; linarith)) h_le_hyp_230 h_le_hyp_10786
    have d₁ := h₁ E₁ (ConvexMeasureNs634.mono h_step_hyp_23638 (by linarith))
    have d₂ := h₂ E ⟨h_step_hyp_57612, by linarith⟩
    have d₃ := h₃ h_zmod_hyp_14 ⟨h_step_hyp_34078, by linarith⟩
    have hcone : w.cone_2 P sc.n a (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14 =
        w.cone_2 P sc.n a E ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14 := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.zmod_eq_lem_432 (w.sys P h7) J.convex_measure_eq_lem_2594 J'.convex_measure_eq_lem_2594 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_hyp_336
      simpa using this
    have d₁' : dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')))) (w.cone_2 P sc.n a fun ω => E ω + h_zmod_hyp_14 ω) ≤
        sc.e + 4 * coreArithmeticDef_620 τ₀ sc.T := (dist_triangle _ _ _).trans (add_le_add d₁ hc)
    calc dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
          (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
        ≤ dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
            (w.cone_2 P sc.n a (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14) +
          dist (w.cone_2 P sc.n a (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a' h_zmod_hyp_14)
            (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ ((sc.e + 4 * coreArithmeticDef_620 τ₀ sc.T) + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) (add_le_add d₁' d₃)) ?_
          rw [hcone]
          refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
          rw [dist_comm (w.cone_2 P sc.n a E), dist_comm (w.cone_2 P sc.n a' h_zmod_hyp_14)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * coreArithmeticDef_620 τ₀ sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have h_lt_hyp_1600 : sc.e ≤ 1 := by linarith
  have h_step_hyp_26470 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [h_lt_hyp_1600, hG, he]
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_hyp_56812
  have h_le_hyp_14812 : 4 * coreArithmeticDef_620 τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith


theorem convex_measure_prop_of_matrix_sum_lem {q Q : ℕ} [NeZero q] [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) :
    (q : ℝ) / Q ≤ 1 / 4 ∧ 0 ≤ 2 * ((q : ℝ) / Q) + 2 * sc.τ ∧
      2 * ((q : ℝ) / Q) + 2 * sc.τ ≤ 2 * (sc.T ^ 4)⁻¹ := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have val_fld_1524 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have val_fld_1694 : (0 : ℝ) < sc.T ^ 6 := by positivity
  have h_ne_zero_hyp_2010 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have h_eq_hyp_4880 : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_hyp_604, inv_mul_eq_div, le_div_iff₀ h_ne_zero_hyp_2010]; exact hQ
  have core_arithmetic_eq_lem_23628 : (4 : ℝ) ≤ sc.T ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 6)
  have h4 : (1 : ℝ) ≤ sc.T ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 4)
  have hsplit : (sc.T ^ 10)⁻¹ = (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have h_le_hyp_6638 : (sc.T ^ 6)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact (inv_le_inv₀ val_fld_1694 (by norm_num)).2 core_arithmetic_eq_lem_23628
  have h_le_hyp_7962 : (sc.T ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
  have h_le_hyp_2686 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 val_fld_1524.le
  have mvpoly_poly_tot_deg_le_lem_206 : (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) :=
    mul_le_mul_of_nonneg_left h_le_hyp_6638 h_le_hyp_2686
  have h_le_hyp_8702 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.zmod_ne_lem_36
  have hτ : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.prop_fld_2020
  have h_lt_hyp_2108 : sc.e ^ 4 ≤ 1 / 4 := by
    have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le he1 4
    linarith [show ((1 : ℝ) / 100) ^ 4 ≤ 1 / 4 by norm_num]
  have hτ' : sc.τ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) := by
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := hτ
      _ = sc.e ^ 4 * (sc.T ^ 4)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 / 4) * (sc.T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right h_lt_hyp_2108 h_le_hyp_2686
      _ = (sc.T ^ 4)⁻¹ * (1 / 4) := mul_comm _ _
  have hr0 : 0 ≤ (q : ℝ) / Q := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

theorem convex_measure_eq_lem_6502 {Γ Δ : Type} {L : towerBound → Γ} {L' : towerBound → Δ} (h_mem_hyp_3192 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hxL : ConvexMeasureConeNs2 L x) (hy : ConvexMeasureConeNs2 L' y) (hy' : ConvexMeasureConeNs2 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : ConvexMeasureConeNs14 (0 : w.A.M.F) := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_zero_lem_854])
  have h_step_hyp_33704 : ConvexMeasureConeNs14 (x ⊞₂ 0) := by rw [convex_measure_eq_lem_2852]; exact convex_measure_eq_lem_3976 hx
  have h := (convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) h_mem_hyp_3192 (convex_measure_eq_lem_3976 hx) i0 h_step_hyp_33704 hxL (Chain2.zmod_eventually_lem_12 L) hy hy').2.2
  simpa only [convex_measure_eq_lem_2438, convex_measure_eq_lem_2852] using h

theorem convex_measure_eq_lem_3542 {Γ Δ : Type} {L : towerBound → Γ} {L' : towerBound → Δ} (h_mem_hyp_3192 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) (hxL : ConvexMeasureConeNs2 L x) (h_step_hyp_11612 : ConvexMeasureConeNs2 L x') (hy : ConvexMeasureConeNs2 L' y) :
    (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
  have h_step_hyp_7886 : ConvexMeasureConeNs14 (x ⊞₂ x') := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hx']; ring)
  have h := (convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) h_mem_hyp_3192 (convex_measure_eq_lem_3976 hx) (convex_measure_eq_lem_3976 hx') h_step_hyp_7886 hxL h_step_hyp_11612 hy
    (Chain2.zmod_eventually_lem_12 L')).2.2
  simpa only [convex_measure_eq_lem_2852] using h

theorem convex_measure_eq_lem_1168 {Γ Δ : Type} {L : towerBound → Γ} {L' : towerBound → Δ} (h_mem_hyp_3192 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) (hxL : ConvexMeasureConeNs2 L x) (h_step_hyp_11612 : ConvexMeasureConeNs2 L x') (hy : ConvexMeasureConeNs2 L' y) :
    dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' := by
  have h_step_hyp_7886 : ConvexMeasureConeNs14 (x ⊞₂ x') := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hx']; ring)
  have h := (convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) h_mem_hyp_3192 (convex_measure_eq_lem_3976 hx) (convex_measure_eq_lem_3976 hx') h_step_hyp_7886 hxL h_step_hyp_11612 hy hy).1
  rw [dist_self] at h
  have h2 : dist (x ⊞₂ y) (x' ⊞₂ y) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end ArtinDedekindLSeries.ConvexMeasureNs626
