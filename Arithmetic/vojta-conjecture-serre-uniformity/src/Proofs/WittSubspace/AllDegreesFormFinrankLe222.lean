import Proofs.AbelianHeights.AllDegreesFormFinrankLe206
import Proofs.CoreArithmetic.AllDegreesFormFinrankLt68
import Proofs.WittSubspace.FAuxFinPlaceIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem finrank_le_lem_222 : 2 ≤ finrankExpDef_4 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp (log_le_lem_1510 F)
  have has_deriv_eq_lem_62 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  unfold finrankExpDef_4
  nlinarith

theorem exp_le_lem_36 : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

theorem finrank_exp_le_lem_12 : 3 * finrankExpDef_4 F ≤ Real.exp (2 * finrankLogDef_14 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := log_le_lem_1510 F
  have hx : Real.exp (discrFinrankLogDef_4 F) ≤ Real.exp (2 * discrFinrankLogDef_4 F) := Real.exp_le_exp.2 (by linarith)
  have has_deriv_eq_lem_62 : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * Real.log (finrank ℚ F)) := by
    rw [show (2 : ℝ) * Real.log (finrank ℚ F) = ((2 : ℕ) : ℝ) * Real.log (finrank ℚ F) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc 3 * finrankExpDef_4 F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) := by
        unfold finrankExpDef_4; ring
    _ ≤ Real.exp 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * discrFinrankLogDef_4 F) := by
        gcongr
        exact exp_le_lem_36
    _ = Real.exp (2 + 2 * Real.log (finrank ℚ F) + 2 * discrFinrankLogDef_4 F) := by
        rw [Real.exp_add, Real.exp_add, has_deriv_eq_lem_62]
    _ ≤ Real.exp (2 * finrankLogDef_14 F) := Real.exp_le_exp.2 (by unfold finrankLogDef_14; nlinarith)

theorem inf_place_ideal_norm_ideal_ne_zero_lem (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    ∃ x z : 𝓞 F, x ≠ 0 ∧ (z : F) = t * x ∧
      (∀ w : InfinitePlace F, finrankExpDef_4 F * Real.exp (AbcStatement.ht t) ≤ 2 * w (x : F) ∧
        w (x : F) ≤ 3 * finrankExpDef_4 F * Real.exp (AbcStatement.ht t)) ∧
      AbcStatement.ht t - Real.log 2 ≤ logNorm x ∧
      (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * finrankExpDef_4 F) ^ finrank ℚ F := by
  classical
  have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExpDef_4 F := lt_of_lt_of_le two_pos finrank_le_lem_222
  obtain ⟨a', c', h_step_hyp_58960, log_height_le_lem_26⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_step_hyp_58960
  have h_step_hyp_42360 : (a' : F) / (c' : F) = t := log_height_le_lem_26
  have h_ne_zero_hyp_82 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have core_arithmetic_prop_lem_2528 : (a' : F) = t * c' := by rw [← h_step_hyp_42360]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (Ideal.dvd_iff_le).2 hle
  have h_ideal_hyp_86 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_ideal_ne_zero_hyp : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at matrix_eq_zero_lem_168; exact h_ideal_hyp_86 matrix_eq_zero_lem_168
  have h_finrank_ne_zero_hyp_2 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at matrix_eq_zero_lem_168; exact h_ideal_hyp_86 matrix_eq_zero_lem_168
  have h_exists_hyp_230 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = t * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [matrix_eq_zero_lem_168]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ h_ne_zero_hyp_82
    rw [hz', core_arithmetic_prop_lem_2528]; ring
  have h_ideal_norm_ideal_lt_hyp_10 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_ideal_ne_zero_hyp (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_ideal_norm_ideal_lt_hyp_18 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_finrank_ne_zero_hyp_2 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : Arithmetic2.F.logNorm c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [matrix_eq_zero_lem_168, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold Arithmetic2.F.logNorm
    rw [← Real.log_mul h_ideal_norm_ideal_lt_hyp_18.ne' h_ideal_norm_ideal_lt_hyp_10.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  set h := AbcStatement.ht t with h_step_hyp_46598
  set S := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS2 : S ≤ finrank ℚ F * Real.log 2 := by
    calc S ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_two (ht w))
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have val_fld_1424 := Arithmetic2.F.finrank_lt_lem_66 F a' c' hc0
  rw [h_step_hyp_42360, hnorm] at val_fld_1424
  have h_eq_hyp_7622 : (finrank ℚ F : ℝ) * h = Real.log (Ideal.absNorm J : ℝ) + S := by linarith
  set CombinatoricsGraphNs300 : InfinitePlace F → ℝ := fun w => Real.exp (h - Real.log (max 1 (w t))) with h_deg_tot_deg_le_hyp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (h - Real.log (max 1 (w t))) = finrank ℚ F * h - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w, CombinatoricsGraphNs300 w ^ w.mult = Real.exp (finrank ℚ F * h - S) := by
    rw [← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul]
  have h_step_hyp_59264 : ∀ w, CombinatoricsGraphNs300 w ≤ Real.exp h := fun w =>
    Real.exp_le_exp.2 (by have := Real.log_nonneg (le_max_left 1 (w t)); linarith)
  have h_exp_le_hyp_76 : ∀ w, Real.exp h ≤ 2 * CombinatoricsGraphNs300 w := by
    intro w
    have hm : 0 < max 1 (w t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have e : CombinatoricsGraphNs300 w = Real.exp h / max 1 (w t) := by
      simp only [h_deg_tot_deg_le_hyp]; rw [Real.exp_sub, Real.exp_log hm]
    rw [e, mul_div_assoc', le_div_iff₀ hm]
    have := max_le one_le_two (ht w)
    have := Real.exp_pos h
    nlinarith
  have h_mem_hyp_3164 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact h_ideal_ne_zero_hyp
  obtain ⟨u, hu, h_step_hyp_48842⟩ := core_arithmetic_eq_lem_23668 F (J : FractionalIdeal (𝓞 F)⁰ F) CombinatoricsGraphNs300 h_mem_hyp_3164 (fun w => Real.exp_pos _) (by
    rw [FractionalIdeal.coeIdeal_absNorm, mvpoly_poly_tot_deg_le_lem_206, show (finrank ℚ F : ℝ) * h - S = Real.log (Ideal.absNorm J : ℝ) by
      linarith, Real.exp_log h_ideal_norm_ideal_lt_hyp_10]
    push_cast; exact le_rfl)
  obtain ⟨x, hxJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨z, hz⟩ := h_exists_hyp_230 x hxJ
  have hxw : ∀ w : InfinitePlace F, finrankExpDef_4 F * Real.exp h ≤ 2 * w (x : F) ∧
      w (x : F) ≤ 3 * finrankExpDef_4 F * Real.exp h := by
    intro w
    obtain ⟨h1, h2⟩ := h_step_hyp_48842 w
    have a1 := mul_le_mul_of_nonneg_left (h_exp_le_hyp_76 w) hμ.le
    have a2 := mul_le_mul_of_nonneg_left (h_step_hyp_59264 w) (by positivity : (0 : ℝ) ≤ 3 * finrankExpDef_4 F)
    exact ⟨by nlinarith, by nlinarith⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := (hxw (Classical.arbitrary _)).1
    rw [h0] at this
    simp at this
    have := Real.exp_pos h
    nlinarith
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx0
  have hzx : (z : F) / (x : F) = t := by rw [hz, mul_div_assoc, div_self hxF, mul_one]
  have val_fld_2760 := Arithmetic2.F.finrank_lt_lem_66 F z x hx0
  rw [hzx] at val_fld_2760
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx0 (h0 x (by simp))
  have h_ideal_norm_ideal_lt_hyp_20 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_step_hyp_17564 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have h_abs_lt_hyp_20 : 0 < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx0)
  have h_abs_hyp_10 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast; rfl
  refine ⟨x, z, hx0, hz, hxw, ?_, ?_⟩
  ·
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (finrank ℚ F : ℝ) * (h - Real.log 2) ≤ Arithmetic2.F.logNorm x := by nlinarith
    unfold logNorm Arithmetic2.artinGaloisDef
    rw [le_div_iff₀ h_lt_hyp_842]
    refine le_trans ?_ (Real.log_le_log h_abs_lt_hyp_20 (le_max_right _ _))
    unfold Arithmetic2.F.logNorm at polynomial_rings_le_of_mvpoly_poly_lem_152
    linarith
  ·
    have mvpoly_poly_ideal_exists_lem_42 : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ (3 * finrankExpDef_4 F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
      calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, (3 * finrankExpDef_4 F * CombinatoricsGraphNs300 w) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
              (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (h_step_hyp_48842 w).2 _)
        _ = (3 * finrankExpDef_4 F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
            rw [Finset.prod_congr rfl (fun w _ => mul_pow (3 * finrankExpDef_4 F) (CombinatoricsGraphNs300 w) w.mult), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mvpoly_poly_tot_deg_le_lem_206]
    have h_log_hyp_340 : Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = Arithmetic2.F.logNorm x + S - finrank ℚ F * h := by
      linarith
    have e : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| * Real.exp (S - finrank ℚ F * h) := by
      rw [← Real.exp_log h_ideal_norm_ideal_lt_hyp_20, h_log_hyp_340, ← Real.exp_log h_abs_lt_hyp_20]
      unfold Arithmetic2.F.logNorm
      rw [← Real.exp_add]; ring_nf
    rw [e, h_abs_hyp_10]
    calc (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * Real.exp (S - finrank ℚ F * h)
        ≤ (3 * finrankExpDef_4 F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) * Real.exp (S - finrank ℚ F * h) :=
          mul_le_mul_of_nonneg_right mvpoly_poly_ideal_exists_lem_42 (Real.exp_pos _).le
      _ = (3 * finrankExpDef_4 F) ^ finrank ℚ F := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

end Arithmetic2.AllDegreesForm
