module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs1792

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

private theorem convex_measure_le_of_abs_zmod_lem_2 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (inf_place_fld_8 : Δ → ℤ) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(inf_place_fld_8 c : ℝ)| ≤ τ₀ * q) {ϱ : ℝ≥0} (h_lt_hyp_82 : ϱ ≤ 1) (h_step_hyp_56770 : ∀ μ, a 0 μ ≤ ϱ) :
    dist (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (J.Y X ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤
      50 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : MatrixLinearNs1134 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) :=
    (Indep.wittSubspaceDef_454 hX hXZ fun c => Equiv.addRight ((inf_place_fld_8 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.prop_fld_2020]
  have h_le_hyp_176 : 0 ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w J hX'
    have hn₂ := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w J hX
    have hd : dist (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (J.Y X ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤
        4 * √sc.T := by
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change norm_integral_eq_of_measurable_lem _ + norm_integral_eq_of_measurable_lem _ ≤ _
      linarith
    have prop_fld_734 : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_step_hyp_27254 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) prop_fld_734
    have hs : √(sc.T / 4) ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_step_hyp_27254, hε, hT])
    have h_le_hyp_1842 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_sum_hyp_338 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ w.A.primeDef_126 P (ϱ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
        (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (ϱ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) ≤
          2 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_30520, hE, h_exp_le_hyp_114⟩ := zmod_le_of_abs_lem hX hXZ inf_place_fld_8 hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_step_hyp_398⟩ := prime_exists_lem_16 (m := ((P : ℕ) ^ sc.n)) hX'
    have matrix_linear_iff_lem_194 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      linarith only [h_mem_hyp_3346, J.hat]
    have h_ne_zero_hyp_1444 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_ne_zero_hyp_1444] at h_exp_le_hyp_114
    have h_step_hyp_49948 : MatrixLinearNs1134 (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.wittSubspaceDef_454 h_step_hyp_57612 h_step_hyp_30520 fun c => Equiv.addRight ((inf_place_fld_8 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨h_step_hyp_398.1, by linarith [h_step_hyp_398.2]⟩
    have d₂ := h₂ E ⟨h_step_hyp_57612, by linarith⟩
    have hcone : w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z = w.cone_2 P sc.n a E ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82, ← (w.core P).convex_measure_eq_zero_lem_566, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun c => ((inf_place_fld_8 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.convex_measure_eq_lem_2594
        (ϱ := ϱ) (fun μ _ => h_step_hyp_56770 μ) h_step_hyp_57612 h_step_hyp_30520
      exact this
    have hp : card_abs_prod_le_lem (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ω)
      have : card_abs_prod_le_lem (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          card_abs_prod_le_lem (fun ω => E'' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ω) +
            card_abs_prod_le_lem (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ω) :=
        ConvexMeasureNs72.convex_measure_le_lem_1206 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_hyp_398.2]
    have h_log_le_hyp_546 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_log_le_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_hyp_49020
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_le_fld_60, mul_le_mul_of_nonneg_left h_log_le_hyp_12 core_arithmetic_le_lem_1142]
    have h_log_le_hyp_148 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (card_abs_prod_le_lem fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (card_abs_prod_le_lem fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_ne_lem_2 (ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_398.1.1 h_step_hyp_49948.1 (fun a b => a - b)) 0
    have hp0 := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have h_step_hyp_27254 : Real.binEntropy (card_abs_prod_le_lem fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_le_hyp_546 h_log_le_hyp_148 (by linarith)
    have absDef_164 : dist (w.cone_2 P sc.n a E'') (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
      refine le_trans (AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) J.convex_measure_eq_lem_2594 (ϱ := ϱ) (fun μ _ => h_step_hyp_56770 μ) h_step_hyp_398.1 h_step_hyp_49948) ?_
      have hs := Real.sqrt_le_sqrt (show H (fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T by linarith)
      have h_le_hyp_3258 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_lt_hyp_82
      have hs0 := Real.sqrt_nonneg (H fun ω => E'' ω - (E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
      have h_lt_hyp_1714 : (0 : ℝ) ≤ ϱ := ϱ.coe_nonneg
      unfold coreArithmeticDef_620
      nlinarith
    rw [w.A.convex_measure_eq_lem_6320, convex_measure_eq_lem_3152 P IsConvexMeasureExistsPred82]
    calc dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.A.primeDef_126 P (J.Y X) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
        ≤ dist (w.A.primeDef_126 P (J.Y (mvpolyPolyDef_12 X (inf_place_fld_8 ∘ Z))) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.cone_2 P sc.n a E'' ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.cone_2 P sc.n a E'' ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist (w.cone_2 P sc.n a (fun ω => E ω + ((inf_place_fld_8 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.A.primeDef_126 P (J.Y X) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_) (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add absDef_164 le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have h_le_hyp_3258 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_lt_hyp_82
  have h_eq_hyp_2042 := CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (CombinatoricsGraphNs232.ConvexMeasureNs14.smul w hFa ϱ) (mul_le_of_le_one_left (by positivity) h_le_hyp_3258)
    (mul_le_of_le_one_left (by positivity) h_le_hyp_3258) (mul_le_of_le_one_left he.le h_le_hyp_3258)
  have h_ne_zero_hyp_744 : (ϱ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hF0, mul_zero]
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx _ hX') (J.approx X hX) h_ne_zero_hyp_744 h_eq_hyp_2042
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_hyp_56812
  linarith

private theorem log_eventually_lem_36 {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 / T ^ 4) :
    coreArithmeticDef_620 x T ≤ 4 / (T * √T) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_1524 : 0 < T ^ 4 := pow_pos val_fld_2864 4
  have val_fld_5644 : 0 < T ^ 3 := pow_pos val_fld_2864 3
  have hx1 : x ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
    exact hx.trans (by rw [div_le_one val_fld_1524]; norm_num at h; linarith)
  have hb := abs_le_lem_1040 h0 hx1
  have complex_analytic_lt_lem_12 : x ^ ((3 : ℝ) / 4) ≤ 3 / T ^ 3 := by
    have h1 := Real.rpow_le_rpow h0 hx (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.div_rpow (by norm_num) val_fld_1524.le] at h1
    have h2 : (T ^ 4 : ℝ) ^ ((3 : ℝ) / 4) = T ^ 3 := by
      rw [← Real.rpow_natCast T 4, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    have h3 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : 0 ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hc
      push_neg at hc
      have core_arithmetic_eq_lem_23628 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
      rw [h4] at core_arithmetic_eq_lem_23628
      norm_num at core_arithmetic_eq_lem_23628
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 val_fld_5644.le)
  have h_step_hyp_16180 : x * T ≤ 4 / T ^ 3 := by
    have h_ne_zero_hyp_318 : T ≠ 0 := val_fld_2864.ne'
    calc x * T ≤ 4 / T ^ 4 * T := mul_le_mul_of_nonneg_right hx val_fld_2864.le
      _ = 4 / T ^ 3 := by field_simp
  have hs : (4 / (T * √T)) ^ 2 = 16 / T ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt val_fld_2864.le]
    ring
  have hsum : Real.binEntropy x + x * T ≤ (4 / (T * √T)) ^ 2 := by
    rw [hs]
    have e1 : 3 * (3 / T ^ 3) = 9 / T ^ 3 := by ring
    have e2 : 9 / T ^ 3 + 4 / T ^ 3 ≤ 16 / T ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) val_fld_5644.le
    nlinarith
  unfold coreArithmeticDef_620
  calc √(Real.binEntropy x + x * T) ≤ √((4 / (T * √T)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 / (T * √T) := Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg val_fld_2864.le (Real.sqrt_nonneg _)))

theorem convex_measure_le_of_log_abs_lem (hT : IsTendstoEqPred20 sc) {Q : ℕ} [NeZero Q] (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc Q a) {θ : ℝ≥0} (h_le_hyp_5112 : ∀ m μ, a m μ ≤ θ) {A : towerBound → ZMod Q}
    (hA : MatrixLinearNs1134 A) {Δ : Type} [Fintype Δ] {β : towerBound → Δ} (hβ : Loc β) (h_eq_hyp_5980 : Indep A β)
    (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q) :
    dist (J.Y (mvpolyPolyDef_12 A (κ ∘ β)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (J.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) ≤
      tendstoDef sc 1 := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have h_step_hyp_14216 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  obtain ⟨s, h_step_hyp_21154⟩ : ∃ s : ℝ, s = sc.T ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_step_hyp_21154]; exact Real.rpow_nonneg val_fld_2864.le _
  have h_lt_hyp_2168 : s ^ 6 = sc.T := by
    rw [h_step_hyp_21154, ← Real.rpow_mul_natCast val_fld_2864.le]
    norm_num
  have h_lt_hyp_524 : 100 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have h := pow_lt_pow_left₀ hlt hs0 (by norm_num : (6 : ℕ) ≠ 0)
    rw [h_lt_hyp_2168] at h
    have : (100 : ℝ) ^ 6 = 10 ^ 12 := by norm_num
    linarith
  have h_lt_hyp_1232 : 0 < s := by linarith
  have h_le_hyp_15132 : √sc.T = s ^ 3 := by
    rw [← h_lt_hyp_2168, show s ^ 6 = (s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h_sum_hyp_8 : tendstoDef sc 1 = (s ^ 2)⁻¹ := by
    unfold tendstoDef
    rw [pow_one, Real.rpow_neg val_fld_2864.le]
    congr 1
    rw [h_step_hyp_21154, ← Real.rpow_mul_natCast val_fld_2864.le]
    norm_num
  have h_exp_hyp_112 : sc.e ≤ (s ^ 9)⁻¹ := by
    have h_le_hyp_11598 : sc.T ^ (-20 : ℝ) = (s ^ 120)⁻¹ := by
      rw [Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← h_lt_hyp_2168, ← pow_mul]
    have h := hT.2.2
    rw [h_le_hyp_11598] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  obtain ⟨τ₀, h_step_hyp_14934⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / sc.T ^ 4 := ⟨_, rfl⟩
  have val_fld_1524 : 0 < sc.T ^ 4 := pow_pos val_fld_2864 4
  have h_le_hyp_10232 : 0 ≤ τ₀ := by rw [h_step_hyp_14934]; positivity
  have hκ' : ∀ d, |(κ d : ℝ)| ≤ τ₀ * Q := fun d => by
    have h := hκ d
    rw [h_step_hyp_14934, one_div, ← div_eq_inv_mul, le_div_iff₀ val_fld_1524]
    linarith
  have h_step_hyp_15398 : τ₀ ≤ 1 / 4 := by
    rw [h_step_hyp_14934]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_le_hyp_13692 4
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at h; linarith)
  have hx : 2 * τ₀ + 2 * sc.τ ≤ 4 / sc.T ^ 4 := by
    have hτ := sc.prop_fld_2020
    have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one val_fld_2864]; linarith)
    have h1 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) val_fld_1524.le
    have h2 : 2 * (1 / sc.T ^ 4) + 2 * (1 / sc.T ^ 4) = 4 / sc.T ^ 4 := by ring
    rw [h_step_hyp_14934]
    linarith
  have hf := log_eventually_lem_36 h_le_hyp_13692 (by linarith [sc.core_arithmetic_lt_lem_244]) hx
  have h_step_hyp_40588 : 50 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T ≤ 130 * (s ^ 9)⁻¹ := by
    have h : 4 / (sc.T * √sc.T) = 4 * (s ^ 9)⁻¹ := by
      rw [h_le_hyp_15132, ← h_lt_hyp_2168, ← pow_add]
      ring
    rw [h] at hf
    linarith
  have h_lt_hyp_1960 : H β ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hH.trans h
  have hHG : H β ≤ sc.G := h_lt_hyp_1960.trans sc.polynomial_rings_le_lem_1844
  have hA' : MatrixLinearNs1134 (mvpolyPolyDef_12 A (κ ∘ β)) := (Indep.wittSubspaceDef_454 hA h_eq_hyp_5980 fun c => Equiv.addRight ((κ c : ℤ) : ZMod Q)).1
  have hinv : ∀ k : ℕ, (s ^ k)⁻¹ = s⁻¹ ^ k := fun k => (inv_pow s k).symm
  have hu0 : 0 < s⁻¹ := inv_pos.2 h_lt_hyp_1232
  have hu : s⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_lt_hyp_524
  rw [h_sum_hyp_8]
  rcases le_or_gt θ 1 with hθ | hθ
  · have h := convex_measure_le_of_abs_zmod_lem_2 J hA hβ h_eq_hyp_5980 hHG κ h_step_hyp_15398 hκ' hθ (fun μ => h_le_hyp_5112 0 μ)
    have h7 : 130 * s⁻¹ ^ 7 ≤ 1 := by
      have := pow_le_pow_left₀ hu0.le hu 7
      nlinarith
    have key : 130 * (s ^ 9)⁻¹ ≤ (s ^ 2)⁻¹ := by
      rw [hinv, hinv]
      have h2 := pow_pos hu0 2
      calc 130 * s⁻¹ ^ 9 = (130 * s⁻¹ ^ 7) * s⁻¹ ^ 2 := by ring
        _ ≤ 1 * s⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h7 h2.le
        _ = s⁻¹ ^ 2 := one_mul _
    linarith
  · have h1 := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 w J hA hβ h_eq_hyp_5980 hHG κ h_step_hyp_15398 hκ'
    have hn : |norm_integral_eq_of_measurable_lem (J.Y (mvpolyPolyDef_12 A (κ ∘ β))) ^ 2 - norm_integral_eq_of_measurable_lem (J.Y A) ^ 2| ≤ 0 := by
      rw [show norm_integral_eq_of_measurable_lem (J.Y (mvpolyPolyDef_12 A (κ ∘ β))) = norm_integral_eq_of_measurable_lem (J.Y A) from ArtinDedekindLSeries.PolynomialRingsNs52.matrix_linear_eq_lem_6050 J.toArtinGaloisNs814.toConvexMeasureNs1988 _ _ hA' hA]
      simp
    have hr := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_le_of_sqrt_abs_lem w.A.toConvexMeasureNs210 hβ hA.1 h_eq_hyp_5980 (J.mean _ hA') (J.mean _ hA)
      (convex_measure_mem_lem_406 w.A.prod (J.mean _ hA)) (J.fix _ hA) h_lt_hyp_1960 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w J hA')
      (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w J hA) h1 hn hθ.le
    rw [h_le_hyp_15132] at hr
    have h_det_hyp_4 : 0 ≤ 50 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
      have := Real.sqrt_nonneg (Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T)
      unfold coreArithmeticDef_620
      linarith
    have h3 : 4 * (50 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) * s ^ 3 ≤ 520 * s⁻¹ ^ 6 := by
      have h := mul_le_mul_of_nonneg_right h_step_hyp_40588 (by positivity : (0 : ℝ) ≤ 4 * s ^ 3)
      have e1 : 130 * (s ^ 9)⁻¹ * (4 * s ^ 3) = 520 * s⁻¹ ^ 6 := by
        rw [hinv]
        field_simp
        ring
      nlinarith
    have h4 : 520 * s⁻¹ ^ 6 ≤ (s⁻¹ ^ 2) ^ 2 := by
      have h2 : 520 * s⁻¹ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        nlinarith
      have h5 := pow_pos hu0 4
      calc 520 * s⁻¹ ^ 6 = (520 * s⁻¹ ^ 2) * s⁻¹ ^ 4 := by ring
        _ ≤ 1 * s⁻¹ ^ 4 := mul_le_mul_of_nonneg_right h2 h5.le
        _ = (s⁻¹ ^ 2) ^ 2 := by ring
    rw [hinv]
    have hsq : dist (J.Y (mvpolyPolyDef_12 A (κ ∘ β)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (J.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) ^ 2 ≤
        (s⁻¹ ^ 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (pow_pos hu0 2).le two_ne_zero).1 hsq

end ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs1792
