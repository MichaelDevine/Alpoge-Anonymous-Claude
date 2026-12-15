module

public import Proofs.ArtinGalois.ArtinGaloisNs776Spec

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_50 (E : SchemesCurvesNs564 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

theorem exp_card_le_lem {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) {k : ℕ} (hk : k < F.r) (h_le_hyp_7250 : E.Z ^ 10 ≤ E.sc.T) :
    (Fintype.card (ArtinGaloisStruct514 F k) : ℝ) ≤ Real.exp E.sc.T := by
  have hr := F.r_eq
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have hd := card_le_lem_50 E
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.prop_fld_1690
  have h_step_hyp_29356 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_step_hyp_36490 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (convexMeasureDef_696 E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
  have h_step_hyp_20978 : ∀ (q : ℕ) [NeZero q], (Fintype.card (convexMeasureDef_696 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_step_hyp_36490, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h_tendsto_hyp_50 : ∀ j, j ≤ F.r → (F.S.N j : ℝ) ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      exact_mod_cast (Nat.le_mul_of_pos_right _ h_le_hyp_11730).trans h
    · exact_mod_cast h.le
  set t : ℝ := (E.top : ℝ) ^ Fintype.card E.w.D with ht
  have h_step_hyp_21644 : (1 : ℝ) ≤ E.top := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.top)
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := one_le_pow₀ h_step_hyp_21644
  have h_step_hyp_34548 : (Fintype.card ((i : Fin k) → convexMeasureDef_696 E.w.D (F.S.N i)) : ℝ) ≤ t ^ k := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin k, (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N i)) : ℝ)) ≤ ∏ _i : Fin k, t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_step_hyp_20978]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h_tendsto_hyp_50 i (by have := i.isLt; omega)) _)
      _ = t ^ k := by simp
  have hBc : (Fintype.card ((i : Fin (F.S.r - k - 1)) → convexMeasureDef_696 E.w.D (F.S.N (k + (i + 2)))) : ℝ) ≤
      t ^ (F.S.r - k - 1) := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin (F.S.r - k - 1), (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N (k + (i + 2)))) : ℝ)) ≤
          ∏ _i : Fin (F.S.r - k - 1), t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_step_hyp_20978]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h_tendsto_hyp_50 _ (by have := i.isLt; omega)) _)
      _ = t ^ (F.S.r - k - 1) := by simp
  have hsum : t ^ k * t ^ (F.S.r - k - 1) ≤ t ^ F.S.r := by
    rw [← pow_add]; exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
  have h_card_le_hyp_268 : (Fintype.card (ArtinGaloisStruct514 F k) : ℝ) ≤ t ^ F.S.r := by
    simp only [ArtinGaloisStruct514, Fintype.card_prod, Nat.cast_mul]
    exact (mul_le_mul h_step_hyp_34548 hBc (Nat.cast_nonneg _) (by positivity)).trans hsum
  have h_log_le_hyp_12 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_log_card_le_hyp_18 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ val_fld_588
    linarith
  have h_step_hyp_34944 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [SchemesCurvesNs564.top]
  have h_eq_hyp_322 : (F.S.r : ℝ) * Real.log t ≤ E.sc.T := by
    rw [ht, Real.log_pow, h_step_hyp_34944, Real.log_pow]
    have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_12
    have e1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) =
        (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) := by ring
    rw [e1]
    have h_le_hyp_5678 : 2 * E.Z ^ 7 ≤ E.Z ^ 10 := by
      have h7 : 0 < E.Z ^ 7 := pow_pos (by linarith) 7
      have h23 : (2 : ℝ) ≤ E.Z ^ 3 := by linarith [le_self_pow₀ val_fld_588 (by norm_num : (3 : ℕ) ≠ 0)]
      calc 2 * E.Z ^ 7 ≤ E.Z ^ 3 * E.Z ^ 7 := mul_le_mul_of_nonneg_right h23 h7.le
        _ = E.Z ^ 10 := by ring
    calc (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)))
        ≤ E.Z * (2 * E.Z ^ 5 * E.Z) := by
          apply mul_le_mul h_lin_indep_hyp_70 _ (by positivity) (by linarith)
          exact mul_le_mul hceil (h_log_card_le_hyp_18.trans h_log_card_le_hyp_24) h0 (by positivity)
      _ = 2 * E.Z ^ 7 := by ring
      _ ≤ E.sc.T := h_le_hyp_5678.trans h_le_hyp_7250
  calc (Fintype.card (ArtinGaloisStruct514 F k) : ℝ) ≤ t ^ F.S.r := h_card_le_hyp_268
    _ = Real.exp (F.S.r * Real.log t) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp E.sc.T := Real.exp_le_exp.2 h_eq_hyp_322

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776

end
