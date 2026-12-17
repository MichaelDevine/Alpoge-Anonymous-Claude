import Proofs.Measure.MeasureIntegralMvpoly2

noncomputable section

open Set Metric

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs229

open MeasureIntegralNs41

variable {N R : ℕ}

private theorem norm_le_of_complex_lem_95 (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (t : Icc (0 : ℝ) 1) :
    ‖(fun m => x m t : AuxStruct22 N)‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m =>
    (ContinuousMap.norm_coe_le_norm (x m) t).trans (norm_le_pi_norm x m)

private theorem mvpoly_dist_le_of_complex_lem (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ z ∈ closedBall (0 : AuxStruct22 N) r, ∀ z' ∈ closedBall (0 : AuxStruct22 N) r, ∀ i l,
      ‖MvPolynomial.eval z (F i l)‖ ≤ M ∧
        ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖ := by
  set Φ : AuxStruct22 N → Fin R → Fin N → ℂ := fun z i l => MvPolynomial.eval z (F i l) with hΦ
  have hd : ContDiff ℂ 1 Φ :=
    contDiff_pi.2 fun i => contDiff_pi.2 fun l => (AnalyticOnNhd.eval_mvPolynomial (F i l)).contDiff
  have hK : IsCompact (closedBall (0 : AuxStruct22 N) r) := isCompact_closedBall 0 r
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨L, hL⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  refine ⟨max M 0, L, le_max_right _ _, L.2, fun z hz z' hz' i l => ⟨?_, ?_⟩⟩
  · calc ‖MvPolynomial.eval z (F i l)‖ = ‖Φ z i l‖ := rfl
      _ ≤ ‖Φ z‖ := (norm_le_pi_norm (Φ z i) l).trans (norm_le_pi_norm (Φ z) i)
      _ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
  · calc ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ = ‖(Φ z - Φ z') i l‖ := rfl
      _ ≤ ‖Φ z - Φ z'‖ := (norm_le_pi_norm ((Φ z - Φ z') i) l).trans (norm_le_pi_norm (Φ z - Φ z') i)
      _ = dist (Φ z) (Φ z') := (dist_eq_norm _ _).symm
      _ ≤ L * dist z z' := hL.dist_le_mul z hz z' hz'
      _ = L * ‖z - z'‖ := by rw [dist_eq_norm]

private theorem mvpoly_aeval_eq_of_complex_lem_15 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R)
    (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (l : Fin N) (t : Icc (0 : ℝ) 1) :
    (∑ i, c i • MvPolynomial.aeval x (F i l)) t = aux_decl_119 F (fun m => x m t) c l := by
  simp [ContinuousMap.sum_apply, aeval_of_complex_lem_2, aux_decl_119]

private theorem norm_le_of_mvpoly_complex_lem_5 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R) (z : AuxStruct22 N)
    (M : ℝ) (hM : ∀ i l, ‖MvPolynomial.eval z (F i l)‖ ≤ M) (l : Fin N) :
    ‖aux_decl_119 F z c l‖ ≤ R * ‖c‖ * M := by
  unfold aux_decl_119
  calc ‖∑ i, c i * MvPolynomial.eval z (F i l)‖ ≤ ∑ i : Fin R, ‖c‖ * M :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm c i) (hM i l) (norm_nonneg _) (norm_nonneg _))
    _ = R * ‖c‖ * M := by simp [mul_assoc]

private theorem norm_le_of_mvpoly_complex_lem_2 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R) (z z' : AuxStruct22 N)
    (L : ℝ) (hL : ∀ i l, ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖)
    (l : Fin N) : ‖aux_decl_119 F z c l - aux_decl_119 F z' c l‖ ≤ R * ‖c‖ * L * ‖z - z'‖ := by
  unfold aux_decl_119
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, (c i * MvPolynomial.eval z (F i l) - c i * MvPolynomial.eval z' (F i l))‖
        ≤ ∑ i : Fin R, ‖c‖ * (L * ‖z - z'‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (norm_le_pi_norm c i) (hL i l) (norm_nonneg _) (norm_nonneg _))
    _ = R * ‖c‖ * L * ‖z - z'‖ := by simp [mul_assoc]

private theorem norm_le_of_mvpoly_complex_lem (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r M : ℝ)
    (hM : ∀ z ∈ closedBall (0 : AuxStruct22 N) r, ∀ i l, ‖MvPolynomial.eval z (F i l)‖ ≤ M) (aux_sym_7333 : 0 ≤ M)
    (y : AuxStruct22 N) (c : AuxStruct22 R) (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (hx : ‖x‖ ≤ r) :
    ‖mvpolyComplexAevalDef_13 F (y, c) x‖ ≤ ‖y‖ + R * ‖c‖ * M := by
  have h0 : 0 ≤ ‖y‖ + R * ‖c‖ * M := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun l => ?_
  have h1 : ‖ContinuousMap.const (Icc (0 : ℝ) 1) (y l)‖ ≤ ‖y‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by simpa using norm_le_pi_norm y l
  have h2 : ‖∑ i, c i • MvPolynomial.aeval x (F i l)‖ ≤ R * ‖c‖ * M := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    rw [mvpoly_aeval_eq_of_complex_lem_15]
    exact norm_le_of_mvpoly_complex_lem_5 F c _ M (hM _ (mem_closedBall_zero_iff.2 ((norm_le_of_complex_lem_95 x t).trans hx))) l
  calc ‖mvpolyComplexAevalDef_13 F (y, c) x l‖
        = ‖ContinuousMap.const (Icc (0 : ℝ) 1) (y l) + aux_sym_2013 (∑ i, c i • MvPolynomial.aeval x (F i l))‖ := rfl
    _ ≤ ‖y‖ + R * ‖c‖ * M := (norm_add_le _ _).trans (add_le_add h1 ((norm_le_of_complex_lem_182 _).trans h2))

private theorem norm_le_of_mvpoly_complex_lem_4 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r L : ℝ) (h_step_14704 : 0 ≤ L)
    (hL : ∀ z ∈ closedBall (0 : AuxStruct22 N) r, ∀ z' ∈ closedBall (0 : AuxStruct22 N) r, ∀ i l,
      ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖)
    (y : AuxStruct22 N) (c : AuxStruct22 R) (x x' : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (hx : ‖x‖ ≤ r) (hx' : ‖x'‖ ≤ r) :
    ‖mvpolyComplexAevalDef_13 F (y, c) x - mvpolyComplexAevalDef_13 F (y, c) x'‖ ≤ R * ‖c‖ * L * ‖x - x'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have he : (mvpolyComplexAevalDef_13 F (y, c) x - mvpolyComplexAevalDef_13 F (y, c) x') l =
      aux_sym_2013 ((∑ i, c i • MvPolynomial.aeval x (F i l)) - ∑ i, c i • MvPolynomial.aeval x' (F i l)) := by
    simp only [Pi.sub_apply, mvpolyComplexAevalDef_13, map_sub]
    abel
  rw [he]
  refine (norm_le_of_complex_lem_182 _).trans ((ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_)
  rw [ContinuousMap.sub_apply, mvpoly_aeval_eq_of_complex_lem_15, mvpoly_aeval_eq_of_complex_lem_15]
  refine (norm_le_of_mvpoly_complex_lem_2 F c _ _ L
    (hL _ (mem_closedBall_zero_iff.2 ((norm_le_of_complex_lem_95 x t).trans hx))
      _ (mem_closedBall_zero_iff.2 ((norm_le_of_complex_lem_95 x' t).trans hx'))) l).trans ?_
  have : ‖(fun m => x m t : AuxStruct22 N) - fun m => x' m t‖ ≤ ‖x - x'‖ := by
    have aux_sym_2202 : ((fun m => x m t : AuxStruct22 N) - fun m => x' m t) = fun m => (x - x') m t := by
      funext m; simp
    rw [aux_sym_2202]; exact norm_le_of_complex_lem_95 (x - x') t
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem complex_dist_le_of_mvpoly_lem (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T : ℝ) (hT : 0 < T) :
    ∃ ρ > 0, ∃ X : AuxStruct22 N × AuxStruct22 R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)), ∀ (y : AuxStruct22 N) (c : AuxStruct22 R),
      ‖y‖ < T → ‖c‖ < ρ →
      MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c)) (Metric.ball 0 (T + 1)) := by
  obtain ⟨M, L, aux_sym_7333, h_step_14704, hML⟩ := mvpoly_dist_le_of_complex_lem F (T + 1)
  set ρ : ℝ := 1 / (2 * (R * (M + L) + 1)) with hρ
  have hD : 0 < R * (M + L) + 1 := by positivity
  have h_step_22640 : 0 < ρ := by positivity
  have h_step_41736 : ∀ c : AuxStruct22 R, ‖c‖ < ρ → R * ‖c‖ * M ≤ 1 / 2 ∧ R * ‖c‖ * L ≤ 1 / 2 := by
    intro c hc
    have hc' : (R * (M + L) + 1) * ‖c‖ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hc.le hD.le
      rw [hρ] at this
      calc (R * (M + L) + 1) * ‖c‖ ≤ (R * (M + L) + 1) * (1 / (2 * (R * (M + L) + 1))) := this
        _ = 1 / 2 := by field_simp
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hn := norm_nonneg c
    constructor <;> nlinarith [mul_nonneg hR aux_sym_7333, mul_nonneg hR h_step_14704, mul_nonneg (mul_nonneg hR h_step_14704) hn,
      mul_nonneg (mul_nonneg hR aux_sym_7333) hn]
  have key : ∀ p : AuxStruct22 N × AuxStruct22 R, ∃ x : Fin N → C(Icc (0 : ℝ) 1, ℂ), ‖p.1‖ < T → ‖p.2‖ < ρ →
      mvpolyComplexAevalDef_13 F p x = x ∧ ‖x‖ ≤ T + 1 := by
    rintro ⟨y, c⟩
    by_cases hp : ‖y‖ < T ∧ ‖c‖ < ρ
    · obtain ⟨hM', hL'⟩ := h_step_41736 c hp.2
      set s : Set (Fin N → C(Icc (0 : ℝ) 1, ℂ)) := closedBall 0 (T + 1)
      have hmaps : MapsTo (mvpolyComplexAevalDef_13 F (y, c)) s s := fun x hx => by
        rw [mem_closedBall_zero_iff] at hx ⊢
        linarith [norm_le_of_mvpoly_complex_lem F (T + 1) M (fun z hz i l => (hML z hz z hz i l).1) aux_sym_7333 y c x hx]
      have hcon : ContractingWith (1 / 2) (hmaps.restrict (mvpolyComplexAevalDef_13 F (y, c)) s s) := by
        refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul ?_⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        rw [mem_closedBall_zero_iff] at ha hb
        have := norm_le_of_mvpoly_complex_lem_4 F (T + 1) L h_step_14704 (fun z hz z' hz' i l => (hML z hz z' hz' i l).2) y c a b ha hb
        simp only [MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        calc ‖mvpolyComplexAevalDef_13 F (y, c) a - mvpolyComplexAevalDef_13 F (y, c) b‖ ≤ R * ‖c‖ * L * ‖a - b‖ := this
          _ ≤ 1 / 2 * ‖a - b‖ := mul_le_mul_of_nonneg_right hL' (norm_nonneg _)
      obtain ⟨x, hxs, hfix, -⟩ := hcon.exists_fixedPoint' (isClosed_closedBall.isComplete) hmaps
        (mem_closedBall_self (by linarith) : (0 : Fin N → C(Icc (0 : ℝ) 1, ℂ)) ∈ s) (edist_ne_top _ _)
      exact ⟨x, fun _ _ => ⟨hfix, mem_closedBall_zero_iff.1 hxs⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose X hX using key
  refine ⟨ρ, h_step_22640, X, fun y c hy hc => ?_⟩
  obtain ⟨hfix, h_step_42629⟩ := hX (y, c) hy hc
  obtain ⟨hM', hL'⟩ := h_step_41736 c hc
  have hlip : ∀ a b : Fin N → C(Icc (0 : ℝ) 1, ℂ), ‖a‖ ≤ T + 1 → ‖b‖ ≤ T + 1 →
      ‖mvpolyComplexAevalDef_13 F (y, c) a - mvpolyComplexAevalDef_13 F (y, c) b‖ ≤ 1 / 2 * ‖a - b‖ := fun a b ha hb =>
    (norm_le_of_mvpoly_complex_lem_4 F (T + 1) L h_step_14704 (fun z hz z' hz' i l => (hML z hz z' hz' i l).2) y c a b ha hb).trans
      (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
  refine ⟨hfix, ?_, fun x hx h_step_53012 => ?_, ?_⟩
  · rw [← hfix]
    linarith [norm_le_of_mvpoly_complex_lem F (T + 1) M (fun z hz i l => (hML z hz z hz i l).1) aux_sym_7333 y c (X (y, c)) h_step_42629]
  · have h := hlip x (X (y, c)) hx h_step_42629
    rw [h_step_53012, hfix] at h
    have : ‖x - X (y, c)‖ = 0 := by linarith [norm_nonneg (x - X (y, c))]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm]
    rw [mem_ball_zero_iff] at ha hb
    simpa using hlip a b ha.le hb.le

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs229
