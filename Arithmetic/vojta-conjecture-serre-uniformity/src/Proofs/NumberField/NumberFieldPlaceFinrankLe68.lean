import Proofs.NumberField.NumberFieldPolyFinrankLe25
import Proofs.NumberField.NumberFieldFinrankLt
import Proofs.NumberField.NumberFieldPlaceFinrankLe33

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_6995 : 2 ≤ finrankExpDef F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp (aux_le_lem_9731 F)
  have aux_sym_5488 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  unfold finrankExpDef
  nlinarith

theorem exp_le_lem_13 : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

theorem exp_le_lem_241 : 3 * finrankExpDef F ≤ Real.exp (2 * aux_sym_7889 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := aux_le_lem_9731 F
  have hx : Real.exp (numberFieldFinrankLogDef_102 F) ≤ Real.exp (2 * numberFieldFinrankLogDef_102 F) := Real.exp_le_exp.2 (by linarith)
  have aux_sym_5488 : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * Real.log (finrank ℚ F)) := by
    rw [show (2 : ℝ) * Real.log (finrank ℚ F) = ((2 : ℕ) : ℝ) * Real.log (finrank ℚ F) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc 3 * finrankExpDef F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) := by
        unfold finrankExpDef; ring
    _ ≤ Real.exp 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * numberFieldFinrankLogDef_102 F) := by
        gcongr
        exact exp_le_lem_13
    _ = Real.exp (2 + 2 * Real.log (finrank ℚ F) + 2 * numberFieldFinrankLogDef_102 F) := by
        rw [Real.exp_add, Real.exp_add, aux_sym_5488]
    _ ≤ Real.exp (2 * aux_sym_7889 F) := Real.exp_le_exp.2 (by unfold aux_sym_7889; nlinarith)

theorem place_finrank_ne_zero_lem_6 (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    ∃ x z : 𝓞 F, x ≠ 0 ∧ (z : F) = t * x ∧
      (∀ w : InfinitePlace F, finrankExpDef F * Real.exp (aux_sym_4157.ht t) ≤ 2 * w (x : F) ∧
        w (x : F) ≤ 3 * finrankExpDef F * Real.exp (aux_sym_4157.ht t)) ∧
      aux_sym_4157.ht t - Real.log 2 ≤ aux_sym_4393 x ∧
      (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * finrankExpDef F) ^ finrank ℚ F := by
  classical
  have h_step_21006 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExpDef F := lt_of_lt_of_le two_pos aux_le_lem_6995
  obtain ⟨a', c', h_step_52186, aux_sym_2075⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_step_52186
  have h_step_37375 : (a' : F) / (c' : F) = t := aux_sym_2075
  have h_step_2319 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have aux_sym_7163 : (a' : F) = t * c' := by rw [← h_step_37375]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, aux_sym_5952⟩ := (Ideal.dvd_iff_le).2 hle
  have h_step_34026 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_9750 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at aux_sym_5952; exact h_step_34026 aux_sym_5952
  have h_step_31870 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at aux_sym_5952; exact h_step_34026 aux_sym_5952
  have h_step_25539 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = t * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [aux_sym_5952]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ h_step_2319
    rw [hz', aux_sym_7163]; ring
  have h_step_30056 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_step_9750 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_step_42000 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_step_31870 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : aux_sym_5167.F.aux_sym_4393 c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [aux_sym_5952, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold aux_sym_5167.F.aux_sym_4393
    rw [← Real.log_mul h_step_42000.ne' h_step_30056.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  set h := aux_sym_4157.ht t with h_step_41166
  set S := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS2 : S ≤ finrank ℚ F * Real.log 2 := by
    calc S ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_two (ht w))
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have aux_sym_2568 := aux_sym_5167.F.aux_lem_19110 F a' c' hc0
  rw [h_step_37375, hnorm] at aux_sym_2568
  have h_step_43670 : (finrank ℚ F : ℝ) * h = Real.log (Ideal.absNorm J : ℝ) + S := by linarith
  set aux_sym_3053 : InfinitePlace F → ℝ := fun w => Real.exp (h - Real.log (max 1 (w t))) with h_step_12667
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (h - Real.log (max 1 (w t))) = finrank ℚ F * h - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have aux_sym_8200 : ∏ w, aux_sym_3053 w ^ w.mult = Real.exp (finrank ℚ F * h - S) := by
    rw [← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul]
  have h_step_52438 : ∀ w, aux_sym_3053 w ≤ Real.exp h := fun w =>
    Real.exp_le_exp.2 (by have := Real.log_nonneg (le_max_left 1 (w t)); linarith)
  have h_step_32454 : ∀ w, Real.exp h ≤ 2 * aux_sym_3053 w := by
    intro w
    have hm : 0 < max 1 (w t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have e : aux_sym_3053 w = Real.exp h / max 1 (w t) := by
      simp only [h_step_12667]; rw [Real.exp_sub, Real.exp_log hm]
    rw [e, mul_div_assoc', le_div_iff₀ hm]
    have := max_le one_le_two (ht w)
    have := Real.exp_pos h
    nlinarith
  have h_step_40867 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact h_step_9750
  obtain ⟨u, hu, h_step_43223⟩ := aux_lem_30585 F (J : FractionalIdeal (𝓞 F)⁰ F) aux_sym_3053 h_step_40867 (fun w => Real.exp_pos _) (by
    rw [FractionalIdeal.coeIdeal_absNorm, aux_sym_8200, show (finrank ℚ F : ℝ) * h - S = Real.log (Ideal.absNorm J : ℝ) by
      linarith, Real.exp_log h_step_30056]
    push_cast; exact le_rfl)
  obtain ⟨x, hxJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨z, hz⟩ := h_step_25539 x hxJ
  have hxw : ∀ w : InfinitePlace F, finrankExpDef F * Real.exp h ≤ 2 * w (x : F) ∧
      w (x : F) ≤ 3 * finrankExpDef F * Real.exp h := by
    intro w
    obtain ⟨h1, h2⟩ := h_step_43223 w
    have a1 := mul_le_mul_of_nonneg_left (h_step_32454 w) hμ.le
    have a2 := mul_le_mul_of_nonneg_left (h_step_52438 w) (by positivity : (0 : ℝ) ≤ 3 * finrankExpDef F)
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
  have aux_sym_4641 := aux_sym_5167.F.aux_lem_19110 F z x hx0
  rw [hzx] at aux_sym_4641
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx0 (h0 x (by simp))
  have h_step_48733 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_step_15488 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have h_step_25305 : 0 < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx0)
  have h_step_3097 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast; rfl
  refine ⟨x, z, hx0, hz, hxw, ?_, ?_⟩
  ·
    have aux_sym_8976 : (finrank ℚ F : ℝ) * (h - Real.log 2) ≤ aux_sym_5167.F.aux_sym_4393 x := by nlinarith
    unfold aux_sym_4393 aux_sym_5167.aux_sym_17
    rw [le_div_iff₀ h_step_21006]
    refine le_trans ?_ (Real.log_le_log h_step_25305 (le_max_right _ _))
    unfold aux_sym_5167.F.aux_sym_4393 at aux_sym_8976
    linarith
  ·
    have aux_sym_10764 : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ (3 * finrankExpDef F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
      calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, (3 * finrankExpDef F * aux_sym_3053 w) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
              (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (h_step_43223 w).2 _)
        _ = (3 * finrankExpDef F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
            rw [Finset.prod_congr rfl (fun w _ => mul_pow (3 * finrankExpDef F) (aux_sym_3053 w) w.mult), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, aux_sym_8200]
    have h_step_34979 : Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = aux_sym_5167.F.aux_sym_4393 x + S - finrank ℚ F * h := by
      linarith
    have e : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| * Real.exp (S - finrank ℚ F * h) := by
      rw [← Real.exp_log h_step_48733, h_step_34979, ← Real.exp_log h_step_25305]
      unfold aux_sym_5167.F.aux_sym_4393
      rw [← Real.exp_add]; ring_nf
    rw [e, h_step_3097]
    calc (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * Real.exp (S - finrank ℚ F * h)
        ≤ (3 * finrankExpDef F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) * Real.exp (S - finrank ℚ F * h) :=
          mul_le_mul_of_nonneg_right aux_sym_10764 (Real.exp_pos _).le
      _ = (3 * finrankExpDef F) ^ finrank ℚ F := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

end aux_sym_5167.aux_sym_10058
