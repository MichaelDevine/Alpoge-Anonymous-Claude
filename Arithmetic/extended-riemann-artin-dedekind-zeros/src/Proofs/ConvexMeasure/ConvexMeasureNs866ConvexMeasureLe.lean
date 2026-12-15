module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem convex_measure_le_of_zmod_lem_70 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {a₁ a₂ : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q₁ a₁)
    (J' : w.ConvexMeasureNs1206 sc q₂ a₂) (ha : ∀ m μ, a₁ m μ ≤ a₂ m μ) {X : towerBound → ZMod q₁} {Y' : towerBound → ZMod q₂}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y')) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 8) (hq : (q₂ : ℝ) ≤ τ₀ * q₁) :
    dist (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤
      24 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
  obtain ⟨hX, hY, h_step_hyp_136⟩ := convex_measure_iff_lem_102.1 hXY
  have hX' : MatrixLinearNs1134 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y')) :=
    (Indep.wittSubspaceDef_454 hX h_step_hyp_136 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q₁)).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have h_step_hyp_23164 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.zmod_ne_lem_36
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have h_le_hyp_10232 : 0 ≤ τ₀ := by
    by_contra hn
    push_neg at hn
    nlinarith only [hn, polynomial_rings_eq_lem_1442, h_step_hyp_23164, hq]
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
        (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y')) ≤ 4 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    have n₃ : sc.ω.ConvexMeasureNs2124 sc.e _ := J'.names Y' hY
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
    obtain ⟨E, h_zmod_hyp_14, h_step_hyp_336, hE, h_step_hyp_43178, hsum⟩ := zmod_ne_lem_20 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_step_hyp_57612, h_step_hyp_34078, h_lt_hyp_2190⟩ := convex_measure_iff_lem_102.1 h_step_hyp_336
    obtain ⟨E'', h_step_hyp_398⟩ := prime_exists_lem_16 (m := ((P : ℕ) ^ sc.n)) hX'
    have matrix_linear_iff_lem_194 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; push_cast; linarith only [h_mem_hyp_3346, J.hat]
    have h_le_hyp_1382 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_hyp_23164]; push_cast; linarith only [h_mem_hyp_3346, J'.hat]
    have h_step_hyp_62604 : (q₂ : ℝ) / q₁ ≤ τ₀ := by rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; linarith
    have h_mvpoly_poly_hyp_42 : MatrixLinearNs1134 (fun ω => E ω + h_zmod_hyp_14 ω) := (Indep.wittSubspaceDef_454 h_step_hyp_34078 h_lt_hyp_2190.symm fun c => Equiv.addLeft c).1
    have d₁ := h₁ E'' ⟨h_step_hyp_398.1, by linarith [h_step_hyp_398.2]⟩
    have d₂ := h₂ E ⟨h_step_hyp_57612, by linarith⟩
    have d₃ := h₃ h_zmod_hyp_14 ⟨h_step_hyp_34078, by linarith⟩
    have hcone : w.cone_2 P sc.n a₁ (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a₂ h_zmod_hyp_14 =
        w.cone_2 P sc.n a₁ E ⊞₂ w.cone_2 P sc.n a₂ h_zmod_hyp_14 := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.zmod_eq_lem_432 (w.sys P h7) J.convex_measure_eq_lem_2594 J'.convex_measure_eq_lem_2594 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_hyp_336
      simpa using this
    have hp : card_abs_prod_le_lem (fun ω => E'' ω - (E ω + h_zmod_hyp_14 ω) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have : card_abs_prod_le_lem (fun ω => E'' ω - (E ω + h_zmod_hyp_14 ω) ≠ 0) ≤
          card_abs_prod_le_lem (fun ω => E'' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ω) +
            card_abs_prod_le_lem (fun ω => E ω + h_zmod_hyp_14 ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ω) :=
        ConvexMeasureNs72.convex_measure_le_lem_1206 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_hyp_398.2]
    have h_log_le_hyp_546 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_log_le_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_hyp_49020
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_le_fld_60, mul_le_mul_of_nonneg_left h_log_le_hyp_12 core_arithmetic_le_lem_1142]
    have h_log_le_hyp_148 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + h_zmod_hyp_14 ω)) ≤
        Real.binEntropy (card_abs_prod_le_lem fun ω => E'' ω - (E ω + h_zmod_hyp_14 ω) ≠ 0) +
          (card_abs_prod_le_lem fun ω => E'' ω - (E ω + h_zmod_hyp_14 ω) ≠ 0) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_ne_lem_2 (ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_398.1.1 h_mvpoly_poly_hyp_42.1 (fun a b => a - b)) 0
    have hp0 := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun ω => E'' ω - (E ω + h_zmod_hyp_14 ω) ≠ 0)
    have h_step_hyp_27254 : Real.binEntropy (card_abs_prod_le_lem fun ω => E'' ω - (E ω + h_zmod_hyp_14 ω) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_le_hyp_546 h_log_le_hyp_148 (by linarith)
    have absDef_164 : dist (w.cone_2 P sc.n a₁ E'') (w.cone_2 P sc.n a₁ (fun ω => E ω + h_zmod_hyp_14 ω)) ≤
        4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
      refine le_trans (AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) J.convex_measure_eq_lem_2594 (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_398.1 h_mvpoly_poly_hyp_42) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    calc dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
          (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
        ≤ dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 Y'))) ⊞₂ w.A.primeDef_126 P (J'.Y Y'))
            (w.cone_2 P sc.n a₁ E'' ⊞₂ w.cone_2 P sc.n a₂ h_zmod_hyp_14) +
          dist (w.cone_2 P sc.n a₁ E'' ⊞₂ w.cone_2 P sc.n a₂ h_zmod_hyp_14)
            (w.cone_2 P sc.n a₁ (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a₂ h_zmod_hyp_14) +
          dist (w.cone_2 P sc.n a₁ (fun ω => E ω + h_zmod_hyp_14 ω) ⊞₂ w.cone_2 P sc.n a₂ h_zmod_hyp_14)
            (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (J'.Y Y')) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + sc.e) + (4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + sc.e) := by
          refine add_le_add (add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) (add_le_add d₁ d₃))
            (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add absDef_164 le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_comm (w.cone_2 P sc.n a₁ E), dist_comm (w.cone_2 P sc.n a₂ h_zmod_hyp_14)]
            exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have h_lt_hyp_1600 : sc.e ≤ 1 := by linarith
  have h_step_hyp_26470 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [h_lt_hyp_1600, hG, he]
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_hyp_56812
  linarith

theorem convex_measure_le_lem_200 {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he1 : e ≤ 1 / T) (h_le_hyp_8702 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : 24 * e + 4 * coreArithmeticDef_620 (2 * ((T ^ 4)⁻¹ / 2) + 2 * τ) T ≤ 100 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have hu0 : 0 < T⁻¹ := inv_pos.2 val_fld_2864
  have h_step_hyp_4510 : T⁻¹ * T = 1 := inv_mul_cancel₀ val_fld_2864.ne'
  have hu1 : T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have he : e ≤ T⁻¹ := by rw [inv_eq_one_div]; exact he1
  have h4 : (T ^ 4)⁻¹ = T⁻¹ ^ 4 := by rw [inv_pow]
  have h_ideal_eq_hyp_18 : e / T = e * T⁻¹ := div_eq_mul_inv e T
  rw [h_ideal_eq_hyp_18] at hτ
  rw [h4, div_eq_mul_inv 100 T]
  have hτ' : τ ≤ T⁻¹ ^ 8 :=
    calc τ ≤ (e * T⁻¹) ^ 4 := hτ
      _ ≤ (T⁻¹ * T⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he hu0.le) 4
      _ = T⁻¹ ^ 8 := by ring
  have h_lt_hyp_562 : T⁻¹ ^ 4 ≤ 1 / 100 := by
    have : T⁻¹ ^ 4 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hu2 : 2 * T⁻¹ ^ 2 ≤ 1 := by
    have : T⁻¹ ^ 2 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have h_sum_mem_hyp_106 : T⁻¹ ^ 8 = T⁻¹ ^ 4 * T⁻¹ ^ 4 := by ring
  have h_le_hyp_8804 : 0 ≤ T⁻¹ ^ 4 := by positivity
  have hx0 : 0 ≤ 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := by positivity
  have hx1 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 2 * T⁻¹ ^ 4 := by nlinarith only [hτ', h_sum_mem_hyp_106, h_lt_hyp_562, h_le_hyp_8804]
  have hx12 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 1 / 2 := by nlinarith only [hx1, h_lt_hyp_562]
  have h_step_hyp_16180 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ≤ √(2 * (T⁻¹ ^ 4 / 2) + 2 * τ) := by
    refine (Real.le_sqrt (by positivity) hx0).2 ?_
    have h_le_hyp_3130 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 1 := by
      calc (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 2 * T⁻¹ ^ 4 * T ^ 2 :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 2 * T⁻¹ ^ 2 * (T⁻¹ * T) ^ 2 := by ring
        _ ≤ 1 := by rw [h_step_hyp_4510, one_pow, mul_one]; exact hu2
    calc ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T) ^ 2
        = (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2) := by ring
      _ ≤ (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * 1 := mul_le_mul_of_nonneg_left h_le_hyp_3130 hx0
      _ = 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := mul_one _
  have hf := core_arithmetic_le_lem_862 hx0 hu0.le hx12 hx1 h_step_hyp_16180
  linarith

theorem zmod_le_lem_92 (h_le_hyp_8424 : ∀ m μ, a m μ ≤ g m μ) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hT : IsTendstoEqPred20 sc) (h_step_hyp_31160 : w.ConvexMeasureNs1206 sc Q' a) (CoreArithmeticNs2996 : w.ConvexMeasureNs1206 sc Q g) {W : towerBound → ZMod Q'}
    {B : towerBound → ZMod Q} {X : towerBound → ZMod q} (h_step_hyp_17938 : MatrixLinearNs1134 fun o => (W o, (B o, X o))) :
    dist (h_step_hyp_31160.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ CoreArithmeticNs2996.Y B)
      (h_step_hyp_31160.Y (fun o => W o + ((X o).val : ZMod Q')) ⊞₂ CoreArithmeticNs2996.Y B) ≤ 100 / sc.T := by
  have val_fld_5822 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W (mvpoly_poly_eq_lem_28 B X)) := h_step_hyp_17938
  obtain ⟨hW, hBX, h_integrable_hyp_114⟩ := convex_measure_iff_lem_102.1 hp
  have hs := Indep.wittSubspaceDef_454 hW h_integrable_hyp_114 fun r : ZMod Q × ZMod q => Equiv.addRight ((r.2.val : ZMod Q'))
  have hA : MatrixLinearNs1134 fun o => W o + ((X o).val : ZMod Q') := hs.1
  have h_submodule_hyp_62 : Indep (fun o => W o + ((X o).val : ZMod Q')) B :=
    ConvexMeasureNs72.convex_measure_eq_lem_5114 (Y := B) hs.2 (fun ω ω' h => congrArg Prod.fst h)
  have hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => W o + ((X o).val : ZMod Q')) B) :=
    convex_measure_iff_lem_102.2 ⟨hA, (convex_measure_iff_lem_102.1 hBX).1, h_submodule_hyp_62⟩
  have val_fld_1524 : 0 < sc.T ^ 4 := by positivity
  have h_step_hyp_15398 : (sc.T ^ 4)⁻¹ / 2 ≤ 1 / 8 := by
    have h_le_hyp_2200 : 4 ≤ sc.T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : sc.T ≤ sc.T ^ 4)
    have : (sc.T ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_2200
    linarith
  have hq : (Q : ℝ) ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := by
    have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have val_fld_1694 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h_step_hyp_48100 : (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) = Q * sc.T ^ 6 / 2 := by
      field_simp
    calc (Q : ℝ) ≤ Q * sc.T ^ 6 / 2 := by nlinarith only [h_ne_zero_hyp_604, val_fld_1694, val_fld_5822]
      _ = (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) := h_step_hyp_48100.symm
      _ ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have key := convex_measure_le_of_zmod_lem_70 h_step_hyp_31160 CoreArithmeticNs2996 h_le_hyp_8424 hAB h_step_hyp_15398 hq
  have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 (fun o => W o + ((X o).val : ZMod Q')) (core_arithmetic_iff_lem_206 B) =
      fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    funext o
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, Int.cast_natCast]
  rw [h_coeff_eq_hyp_48] at key
  exact key.trans (convex_measure_le_lem_200 val_fld_5822 sc.polynomial_rings_lt_lem_40.le sc.tot_deg_le_lem_36 sc.core_arithmetic_lt_lem_244.le sc.prop_fld_2020)

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866
