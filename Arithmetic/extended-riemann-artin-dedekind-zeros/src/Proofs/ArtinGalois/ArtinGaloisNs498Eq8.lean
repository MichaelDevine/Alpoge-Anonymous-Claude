module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs498

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem val_eq_lem_8 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q ∧ ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 R.q' ∧
      (Fintype.card ArtinGaloisNs846.w.D : ℝ) * R.q' ≤ R.sc'.τ * ArtinGaloisNs846.q / 32 := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have h_log_le_hyp_1176 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  refine ⟨(128 * max B 0 + Real.log (Q : ℝ) + 2) ^ 4 + 8, fun ArtinGaloisNs846 R hx => ?_⟩
  have hS0 : 2 ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2 := by linarith
  have h_le_hyp_6580 : (8 : ℝ) ≤ ArtinGaloisNs846.x := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2) 4]
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  obtain ⟨s, hs0, h_le_hyp_1842⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = ArtinGaloisNs846.x := ⟨√(√ArtinGaloisNs846.x), Real.sqrt_nonneg _, by
    calc √(√ArtinGaloisNs846.x) ^ 4 = (√(√ArtinGaloisNs846.x) ^ 2) ^ 2 := by ring
      _ = ArtinGaloisNs846.x := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0.le]⟩
  have hsS : 128 * max B 0 + Real.log (Q : ℝ) + 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hs0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have spos : 0 < s := by linarith
  have h_log_lt_hyp_58 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have diff_on_diff_exists_lem_8 : Real.log ArtinGaloisNs846.x ≤ 4 * s := by
    have h1 : Real.log ArtinGaloisNs846.x = 4 * Real.log s := by rw [← h_le_hyp_1842, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos spos
    linarith
  have hc1 : 1 ≤ c := le_trans R.prop_fld_356 R.prop_fld_2240
  have hT : (100 : ℝ) ≤ ArtinGaloisNs846.sc.T := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have h_mem_hyp_1064 : ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hh : ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.h := le_trans h_mem_hyp_1064 ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_le_hyp_13990 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.sc.lo :=
    le_trans h_mem_hyp_2814 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784)
  have h_le_hyp_3136 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo := by linarith
  have h_le_hyp_11400 : ArtinGaloisNs846.sc.lo ≤ ArtinGaloisNs846.sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := R.sc'.ω.S) (f := R.sc'.ω.w)
      (by rw [R.sc'.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    have hw := R.sc'.computable_exists_lem_38 P hP
    rw [R.prop_fld_1988, R.Y'_eq] at hw
    linarith [hw.1, hw.2]
  have h_le_hyp_11368 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.Y := by linarith
  have h_mem_hyp_2608 : (0 : ℝ) < ArtinGaloisNs846.sc.Y := by linarith
  have h_le_hyp_4514 : 0 ≤ Real.log ArtinGaloisNs846.sc.Y := Real.log_nonneg h_le_hyp_11368
  have h_eq_hyp_1020 : Real.log ArtinGaloisNs846.sc.Y ≤ max B 0 * (4 * s) := by
    have h1 := ArtinGaloisNs846.prime_val_lt_lem_2.log_le_fld_68
    have h2 : B * Real.log ArtinGaloisNs846.x ≤ max B 0 * Real.log ArtinGaloisNs846.x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h_log_lt_hyp_58
    have h3 : max B 0 * Real.log ArtinGaloisNs846.x ≤ max B 0 * (4 * s) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hB'
    linarith
  have h_le_hyp_8546 : (5 : ℝ) ≤ Q := by exact_mod_cast R.prop_fld_470
  have h_mem_hyp_2086 : (0 : ℝ) < ArtinGaloisNs846.q := by exact_mod_cast Nat.pos_of_ne_zero ArtinGaloisNs846.val_fld_724.out
  have h_exp_hyp_136 : Real.exp (ArtinGaloisNs846.x ^ 2) ≤ ArtinGaloisNs846.q := by
    have := Real.exp_le_exp.mpr ArtinGaloisNs846.log_le_fld_28
    rwa [Real.exp_log h_mem_hyp_2086] at this
  have matrix_linear_iff_lem_194 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 + 1 := by
    unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have h_eq_hyp_322 : (Q : ℝ) * ArtinGaloisNs846.sc.Y ^ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 + 4) ≤ ArtinGaloisNs846.q := by
    refine le_trans ?_ h_exp_hyp_136
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hMr : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 + 4 : ℕ) : ℝ) ≤ s ^ 4 * (4 * s) ^ 2 + 5 := by
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log ArtinGaloisNs846.x ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ h_log_lt_hyp_58 diff_on_diff_exists_lem_8 2
      have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hx0.le
      push_cast
      rw [h_le_hyp_1842]
      linarith
    have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul hMr h_eq_hyp_1020 h_le_hyp_4514 (by positivity)
    have hx2 : ArtinGaloisNs846.x ^ 2 = s ^ 8 := by rw [← h_le_hyp_1842]; ring
    have e1 : s ^ 7 * (128 * max B 0 + Real.log (Q : ℝ) + 2) ≤ s ^ 7 * s :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hs1 : 1 ≤ s := by linarith
    have h7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have e2 : max B 0 * s ≤ max B 0 * s ^ 7 := mul_le_mul_of_nonneg_left h7 hB'
    have matrix_linear_eq_lem_9940 : Real.log (Q : ℝ) * 1 ≤ Real.log (Q : ℝ) * s ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) h_log_le_hyp_1176
    have hP : Real.log (Q : ℝ) + (s ^ 4 * (4 * s) ^ 2 + 5) * (max B 0 * (4 * s)) ≤ s ^ 8 := by
      nlinarith [mul_nonneg hB' hs0, pow_nonneg hs0 7]
    linarith
  have h_eq_hyp_292 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := by simp [ArtinGaloisNs1672.q']
  have h_le_hyp_7746 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_step_hyp_3212 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo ^ 3 := one_le_pow₀ h_le_hyp_3136
  have h_step_hyp_25678 : (R.q' : ℝ) * ArtinGaloisNs846.sc.lo ^ 3 ≤ ArtinGaloisNs846.q := by rw [h_eq_hyp_292]; exact R.prop_fld_1184
  have h_norm_le_hyp_102 : (R.q' : ℝ) ≤ ArtinGaloisNs846.q := by nlinarith
  have hd : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.x := by
    have hdc : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 := ArtinGaloisNs846.w.val_fld_6436.convex_measure_le_lem_1108
    have polynomial_rings_eq_lem_148 := ArtinGaloisNs846.prime_val_lt_lem_2.artin_galois_le_lem_1856
    have h_step_hyp_15620 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 ArtinGaloisNs846.w.artinGaloisDef_1328 with h1 | h1
    · have : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D := Nat.cast_nonneg _
  have h_le_hyp_1776 : ArtinGaloisNs846.x ^ 4 ≤ (R.q₀ : ℝ) := by
    have hE : (4 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith [R.prop_fld_306]) (Nat.cast_nonneg _)
      linarith [R.prop_fld_306]
    calc ArtinGaloisNs846.x ^ 4 = ArtinGaloisNs846.x ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hE)
      _ ≤ R.q₀ := R.prop_fld_724
  have val_fld_588 : (1 : ℝ) ≤ R.Z := by linarith [R.prop_fld_1142]
  have h_le_hyp_406 : (R.q₀ : ℝ) ≤ R.Z := by
    have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ polynomial_rings_eq_lem_1442 (by omega)
    have hxp : 1 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
      Real.one_le_rpow hx1 (by linarith [R.prop_fld_306])
    have := R.card_le_fld_14
    nlinarith [mul_le_mul_of_nonneg_left hxp (by linarith : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)))]
  have h_card_hyp_30 : 1 ≤ convexMeasureDef_830 := by
    by_contra h0
    have h_deriv_hyp_28 : convexMeasureDef_830 = 0 := by omega
    have := R.sc'.artin_galois_le_lem_1846
    have key : ∀ n : ℕ, n = 0 → R.Z ^ n = 1 := fun n hn => by rw [hn, pow_zero]
    rw [R.prop_fld_284, key convexMeasureDef_830 h_deriv_hyp_28] at this
    norm_num at this
  have hZT : R.Z ≤ R.sc'.T := by rw [R.prop_fld_284]; exact le_self_pow₀ val_fld_588 (by omega)
  have h_step_hyp_59736 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log ArtinGaloisNs846.q ≤ R.sc'.T := by
    have hl := ArtinGaloisNs846.log_eventually_lem_2
    have h_log_lt_hyp_62 : 0 ≤ Real.log ArtinGaloisNs846.q := le_trans (sq_nonneg _) ArtinGaloisNs846.log_le_fld_28
    have h1 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log ArtinGaloisNs846.q ≤ ArtinGaloisNs846.x * (2 * ArtinGaloisNs846.x ^ 2) :=
      mul_le_mul hd hl h_log_lt_hyp_62 hx0.le
    have h2 : ArtinGaloisNs846.x * (2 * ArtinGaloisNs846.x ^ 2) ≤ ArtinGaloisNs846.x ^ 4 :=
      calc ArtinGaloisNs846.x * (2 * ArtinGaloisNs846.x ^ 2) = 2 * ArtinGaloisNs846.x ^ 3 := by ring
        _ ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 3 := mul_le_mul_of_nonneg_right   (by linarith) (by positivity)
        _ = ArtinGaloisNs846.x ^ 4 := by ring
    linarith
  have h_log_le_hyp_598 : ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.sc.lo ^ 4 ≤ ArtinGaloisNs846.sc.Y ^ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 + 4) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_le_hyp_11400 4) (by positivity)
  have h_le_hyp_4050 : ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.sc.lo ≤ ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.sc.lo ^ 4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_hyp_3136 (by norm_num)) (by positivity)
  have h_step_hyp_59902 : ArtinGaloisNs846.sc.Y ^ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 + 4) ≤ (Q : ℝ) * ArtinGaloisNs846.sc.Y ^ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 + 4) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h_prod_ne_zero_hyp_2 : (Q : ℝ) * (ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.sc.lo ^ 4) ≤ ArtinGaloisNs846.q :=
    le_trans (mul_le_mul_of_nonneg_left h_log_le_hyp_598 (by linarith)) h_eq_hyp_322
  unfold ConvexMeasureNs1540
  rw [R.Y'_eq, R.prop_fld_1988]
  refine ⟨⟨by linarith, h_step_hyp_59736⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    have hmax := R.val_fld_1696
    have h_step_hyp_4534 : (ArtinGaloisNs846.q : ℝ) < R.q' * ((Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 3) := by
      rw [h_eq_hyp_292]; calc (ArtinGaloisNs846.q : ℝ) < (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 := hmax
        _ = _ := by ring
    have hlhs : ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.sc.lo * ((Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 3) ≤ ArtinGaloisNs846.q := by
      have : ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.sc.lo * ((Q : ℝ) * ArtinGaloisNs846.sc.lo ^ 3) =
          (Q : ℝ) * (ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.sc.lo ^ 4) := by ring
      rw [this]
      exact h_prod_ne_zero_hyp_2
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs h_step_hyp_4534) (by positivity)).le
  · have := Real.log_le_log h_le_hyp_7746 h_norm_le_hyp_102
    have hl : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log ArtinGaloisNs846.q :=
      mul_le_mul_of_nonneg_left this core_arithmetic_exists_lem_828
    linarith
  ·
    have h_card_lt_hyp := R.val_fld_5282
    have h_step_hyp_34096 : R.val_fld_2746.β⁻¹ ≤ R.sc'.τ := h_card_lt_hyp.1.1.2
    have h_norm_lt_hyp_98 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
    have h_lt_hyp_1746 : 0 < R.val_fld_2746.β := by
      refine lt_of_lt_of_le ?_ R.exp_le_fld_4
      have : 0 < ArtinGaloisNs846.h := by linarith
      positivity
    have h_step_hyp_28420 := R.prop_fld_868
    have h32 : 32 * ArtinGaloisNs846.x ^ 2 ≤ (R.q₀ : ℝ) ^ 2 := by
      have hx2 : (32 : ℝ) ≤ ArtinGaloisNs846.x ^ 2 := by
        have := mul_le_mul h_le_hyp_6580 h_le_hyp_6580 (by norm_num) hx0.le
        nlinarith
      have e1 : 32 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 4 :=
        calc 32 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 2 * ArtinGaloisNs846.x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = ArtinGaloisNs846.x ^ 4 := by ring
      have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
      exact le_trans e1 (le_trans h_le_hyp_1776 (le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)))
    have h_le_hyp_2020 : 0 ≤ ArtinGaloisNs846.h := by linarith
    have h_step_hyp_57952 : R.val_fld_2746.β * (32 * ArtinGaloisNs846.x) ≤ ArtinGaloisNs846.h := by
      have : ArtinGaloisNs846.h * ArtinGaloisNs846.x / (R.q₀ : ℝ) ^ 2 * (32 * ArtinGaloisNs846.x) ≤ ArtinGaloisNs846.h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h32 h_le_hyp_2020]
      nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_28420 (by linarith : (0 : ℝ) ≤ 32 * ArtinGaloisNs846.x)]
    have h_le_hyp_10460 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.sc.lo ^ 3 := le_trans h_le_hyp_13990 (le_self_pow₀ h_le_hyp_3136 (by norm_num))
    have h_eq_hyp_600 : 32 * (Fintype.card ArtinGaloisNs846.w.D : ℝ) * R.q' * R.val_fld_2746.β ≤ ArtinGaloisNs846.q := by
      have h1 : 32 * (Fintype.card ArtinGaloisNs846.w.D : ℝ) * R.q' * R.val_fld_2746.β ≤ R.q' * (R.val_fld_2746.β * (32 * ArtinGaloisNs846.x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 32 * R.q' * R.val_fld_2746.β)]
      have h2 : (R.q' : ℝ) * (R.val_fld_2746.β * (32 * ArtinGaloisNs846.x)) ≤ R.q' * ArtinGaloisNs846.sc.lo ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans h_step_hyp_57952 h_le_hyp_10460) h_le_hyp_7746.le
      linarith
    have h3 : 32 * (Fintype.card ArtinGaloisNs846.w.D : ℝ) * R.q' ≤ ArtinGaloisNs846.q / R.val_fld_2746.β := by
      rw [le_div_iff₀ h_lt_hyp_1746]; exact h_eq_hyp_600
    have h4 : ArtinGaloisNs846.q / R.val_fld_2746.β ≤ R.sc'.τ * ArtinGaloisNs846.q := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h_step_hyp_34096 h_mem_hyp_2086.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs498
