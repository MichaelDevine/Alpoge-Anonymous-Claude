module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CoreArithmetic.CoreArithmeticNs1232CoreArithmeticLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1002

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_le_lem_2876 (hT : IsTendstoEqPred20 sc) : 32 / sc.T ≤ tendstoDef sc 1 := by
  have h_step_hyp_54196 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_hyp_54196
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_lt_hyp_1728 _
  have h_ne_zero_hyp_1544 : u ≠ 0 := hu0.ne'
  have h_step_hyp_98 : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have h_sum_hyp_8 : tendstoDef sc 1 = u⁻¹ := by
    unfold tendstoDef; rw [pow_one, Real.rpow_neg h_lt_hyp_1728.le, ← hu]
  have h_coeff_hyp_12 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_step_hyp_98] at h_step_hyp_54196
    exact (not_le.2 hlt) h_step_hyp_54196
  rw [h_sum_hyp_8, h_step_hyp_98, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem convex_measure_le_lem_2816 {π L x : ℝ} (h0 : 0 ≤ π) (hx : 0 < x) (hx1 : x ≤ 1 / 100) (hπ : π ≤ x ^ 4)
    (hL : π * L ≤ x ^ 2) : Real.binEntropy π + π * L ≤ (2 * x) ^ 2 := by
  have h_le_hyp_7894 : x ^ 4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hb := abs_le_lem_1040 h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ x ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (x ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = x ^ 3 := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]; norm_num
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) (sq_nonneg x)
    nlinarith
  nlinarith

theorem convex_measure_le_of_zmod_lem_136 (hT : IsTendstoEqPred20 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : towerBound → ZMod q}
    {Y' : towerBound → ZMod q'} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ tendstoDef sc 1 := by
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
    have hb := convex_measure_le_lem_2816 h_le_hyp_10232 hx hx1 (by rw [h_le_hyp_7894]; linarith) hL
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
  have h32 := convex_measure_le_lem_2876 hT
  have h_eq_hyp_154 := CoreArithmeticNs1232.core_arithmetic_le_lem_5854 hT
  have h_step_hyp_45116 : 48 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have h_norm_lt_hyp_22 : 16 / sc.T = (32 / sc.T) / 2 := by ring
  have h_le_hyp_14812 : 4 * coreArithmeticDef_620 τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith

theorem convex_measure_prop_lem_308 {a b : ℕ → ℝ → ℝ≥0} (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q]
    [NeZero Q'] (J : w.ConvexMeasureNs1206 sc Q a) (J' : w.ConvexMeasureNs1206 sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : IsTendstoEqPred20 sc) :
    Le (zmodZmodDef_162 Q Q') J.toArtinGaloisNs814.toConvexMeasureNs1988 J'.toArtinGaloisNs814.toConvexMeasureNs1988 (tendstoDef sc 1) := by
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_log_hyp_334 => ?_⟩
  have h_coeff_eq_hyp_48 : (fun o => zmodZmodDef_162 Q Q' (A o) (X o)) = mvpolyPolyDef_12 A (core_arithmetic_iff_lem_206 X) := by
    funext o; simp [zmodZmodDef_162, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
  show dist (J.Y A ⊞₂ J'.Y X) (J.Y (fun o => zmodZmodDef_162 Q Q' (A o) (X o)) ⊞₂ J'.Y X) ≤ tendstoDef sc 1
  rw [h_coeff_eq_hyp_48, dist_comm]
  exact convex_measure_le_of_zmod_lem_136 hT J J' hab h_log_hyp_334 hQ

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1002
