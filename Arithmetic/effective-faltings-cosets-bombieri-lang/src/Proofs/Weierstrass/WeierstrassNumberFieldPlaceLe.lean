module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module Height

private lemma norm_le_of_weierstrass_complex_lem_8 (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) :
    max 1 ‖V.c₄ ^ 3 / V.Δ‖ ≤ auxDef_564 V / ‖V.Δ‖ ∧
      auxDef_564 V / ‖V.Δ‖ ≤ 1729 * max 1 ‖V.c₄ ^ 3 / V.Δ‖ := by
  have hD : 0 < ‖V.Δ‖ := norm_pos_iff.mpr hV
  have hrel := V.c_relation
  have h1728 : ‖(1728 : ℂ) * V.Δ‖ = 1728 * ‖V.Δ‖ := by
    rw [norm_mul]; norm_num
  have ha : ‖V.c₄ ^ 3‖ ≤ ‖V.c₆ ^ 2‖ + 1728 * ‖V.Δ‖ := by
    rw [← h1728]
    calc ‖V.c₄ ^ 3‖ = ‖V.c₆ ^ 2 + 1728 * V.Δ‖ := by rw [hrel]; ring_nf
      _ ≤ _ := norm_add_le _ _
  have hb : ‖V.c₆ ^ 2‖ ≤ ‖V.c₄ ^ 3‖ + 1728 * ‖V.Δ‖ := by
    rw [← h1728]
    calc ‖V.c₆ ^ 2‖ = ‖V.c₄ ^ 3 + -(1728 * V.Δ)‖ := by rw [hrel]; ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg])
  have hab : 1728 * ‖V.Δ‖ ≤ ‖V.c₄ ^ 3‖ + ‖V.c₆ ^ 2‖ := by
    rw [← h1728, hrel, sub_eq_add_neg]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  rw [norm_pow, norm_pow] at ha hb hab
  have hj : ‖V.c₄ ^ 3 / V.Δ‖ = ‖V.c₄‖ ^ 3 / ‖V.Δ‖ := by rw [norm_div, norm_pow]
  rw [hj]
  unfold auxDef_564
  set a := ‖V.c₄‖ ^ 3
  set b := ‖V.c₆‖ ^ 2
  have ha0 : 0 ≤ a := by positivity
  constructor
  · refine max_le ?_ ?_
    · rw [le_div_iff₀ hD, one_mul]
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · exact div_le_div_of_nonneg_right (le_max_left _ _) hD.le
  · rw [div_le_iff₀ hD]
    have hm : a / ‖V.Δ‖ ≤ max 1 (a / ‖V.Δ‖) := le_max_right _ _
    have hm1 : 1 ≤ max 1 (a / ‖V.Δ‖) := le_max_left _ _
    have hae : a = a / ‖V.Δ‖ * ‖V.Δ‖ := by field_simp
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith

private lemma norm_log_le_of_weierstrass_lem_3 (hL : weierstrassComplexDef) {C : ℝ}
    (hU : ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
      curveArea_2 W ≤ C * auxDef_564 W ^ (-(1 / 6 : ℝ)) * (1 + log (auxDef_564 W / ‖W.Δ‖)))
    (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) :
    log (max 1 ‖V.c₄ ^ 3 / V.Δ‖) + log (‖V.Δ‖ * curveArea_2 V ^ 6) ≤
      6 * log C + 6 * log (1 + log 1729 + log (max 1 ‖V.c₄ ^ 3 / V.Δ‖)) := by
  obtain ⟨hmt, htm⟩ := norm_le_of_weierstrass_complex_lem_8 V hV
  set m := max 1 ‖V.c₄ ^ 3 / V.Δ‖ with h_step_11530
  set S := auxDef_564 V
  set D := ‖V.Δ‖
  set A := curveArea_2 V
  have hm1 : 1 ≤ m := le_max_left _ _
  have hD : 0 < D := norm_pos_iff.mpr hV
  have aux_sym_799 : 1 ≤ S / D := hm1.trans hmt
  have hS : 0 < S := by
    have := (le_div_iff₀ hD).mp aux_sym_799
    linarith
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS _
  have hlt : 0 ≤ log (S / D) := log_nonneg aux_sym_799
  have hA : 0 < A := hp.trans_le (hL V hV)
  have hAU := hU V hV
  have hC : 0 < C := by
    by_contra hC
    have : C * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / D)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hC) hp.le)
        (by linarith)
    linarith
  have aux_sym_5406 : (S ^ (-(1 / 6 : ℝ))) ^ 6 = S⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hS.le]
    norm_num
    exact rpow_neg_one S
  have h_step_55556 : A ^ 6 ≤ C ^ 6 * S⁻¹ * (1 + log (S / D)) ^ 6 := by
    calc A ^ 6 ≤ (C * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / D))) ^ 6 :=
          pow_le_pow_left₀ hA.le hAU 6
      _ = _ := by rw [mul_pow, mul_pow, aux_sym_5406]
  have h_step_2030 : m * (D * A ^ 6) ≤ (C * (1 + log (S / D))) ^ 6 := by
    have h_step_23288 : m * D ≤ S := by
      have := (le_div_iff₀ hD).mp hmt
      linarith
    calc m * (D * A ^ 6) = (m * D) * A ^ 6 := by ring
      _ ≤ S * A ^ 6 := mul_le_mul_of_nonneg_right h_step_23288 (by positivity)
      _ ≤ S * (C ^ 6 * S⁻¹ * (1 + log (S / D)) ^ 6) := mul_le_mul_of_nonneg_left h_step_55556 hS.le
      _ = (C * (1 + log (S / D))) ^ 6 := by field_simp
  have hpos : 0 < m * (D * A ^ 6) := by positivity
  have aux_sym_5417 := log_le_log hpos h_step_2030
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul hC.ne' (by positivity)] at aux_sym_5417
  have h_step_28252 : log (1 + log (S / D)) ≤ log (1 + log 1729 + log m) := by
    refine log_le_log (by linarith) ?_
    have : log (S / D) ≤ log (1729 * m) := log_le_log (by linarith) htm
    rw [log_mul (by norm_num) (by positivity)] at this
    linarith
  push_cast at aux_sym_5417
  linarith

private lemma ring_hom_complex_le_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (x : F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ logHeight₁ x := by
  classical
  have heq : ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) := by
    rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hc : ∀ σ ∈ ({σ | InfinitePlace.mk σ = w} : Finset (F →+* ℂ)),
        log (max 1 ‖σ x‖) = log⁺ (w x) := by
      intro σ hσ
      rw [← (Finset.mem_filter.mp hσ).2, InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [heq, NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)

private lemma log_card_le_of_finset_lem_21 {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (y : ι → ℝ) (hy : ∀ i ∈ s, 0 < y i) :
    ∑ i ∈ s, log (y i) ≤ s.card * log ((∑ i ∈ s, y i) / s.card) := by
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have aux_sym_5952 := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹)
    (p := y) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) (fun i hi ↦ hy i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at aux_sym_5952
  rw [div_eq_inv_mul]
  calc ∑ i ∈ s, log (y i) = s.card * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, log (y i)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left aux_sym_5952 hn.le

theorem aux_lem_17829 : auxDef_8781 := by
  intro hL ⟨C, hU⟩
  refine ⟨6 * log C + 6 * log (1 + log 1729), fun F _ _ W hW ↦ ?_⟩
  set K₀ : ℝ := 1 + log 1729 with hK₀
  have h_step_47378 : 1 ≤ K₀ := by
    have : 0 ≤ log (1729 : ℝ) := log_nonneg (by norm_num)
    linarith
  set d : ℝ := (finrank ℚ F : ℝ) with h_step_42880
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : ((Finset.univ : Finset (F →+* ℂ)).card : ℝ) = d := by
    rw [Finset.card_univ, NumberField.Embeddings.card]
  set m : (F →+* ℂ) → ℝ := fun σ ↦ log (max 1 ‖σ (aux_sym_4971 W)‖) with h_step_11530
  have hm0 : ∀ σ, 0 ≤ m σ := fun σ ↦ log_nonneg (le_max_left _ _)
  have hσ : ∀ σ : F →+* ℂ, m σ + log (‖σ W.Δ‖ * curveArea_2 (W.map σ) ^ 6) ≤
      6 * log C + 6 * log (K₀ + m σ) := by
    intro σ
    have hV : (W.map σ).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero σ).mpr hW
    have h := norm_log_le_of_weierstrass_lem_3 hL hU (W.map σ) hV
    have hj : σ (aux_sym_4971 W) = (W.map σ).c₄ ^ 3 / (W.map σ).Δ := by
      simp [aux_sym_4971, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
    rw [WeierstrassCurve.map_Δ] at h
    simp only [h_step_11530, hj, WeierstrassCurve.map_Δ] at h ⊢
    exact h
  set AuxNs1334 := ∑ σ : F →+* ℂ, m σ with h_step_16336
  set h_step_54706 := ∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea_2 (W.map σ) ^ 6) with h_step_47906
  have hsum : AuxNs1334 + h_step_54706 ≤ d * (6 * log C) + 6 * ∑ σ : F →+* ℂ, log (K₀ + m σ) := by
    rw [h_step_16336, h_step_47906, ← Finset.sum_add_distrib, Finset.mul_sum]
    calc _ ≤ ∑ σ : F →+* ℂ, (6 * log C + 6 * log (K₀ + m σ)) := Finset.sum_le_sum fun σ _ ↦ hσ σ
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have aux_sym_8036 : (Finset.univ : Finset (F →+* ℂ)).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, NumberField.Embeddings.card]
    exact Module.finrank_pos
  have aux_sym_5952 := log_card_le_of_finset_lem_21 Finset.univ aux_sym_8036 (fun σ ↦ K₀ + m σ)
    (fun σ _ ↦ by have := hm0 σ; linarith)
  rw [hcard, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at aux_sym_5952
  have h_step_47938 : (d * K₀ + AuxNs1334) / d = K₀ + AuxNs1334 / d := by field_simp
  rw [h_step_47938] at aux_sym_5952
  have h_step_43670 : AuxNs1334 / d ≤ ht (aux_sym_4971 W) := by
    unfold ht
    exact div_le_div_of_nonneg_right (ring_hom_complex_le_of_number_field_lem_2 (aux_sym_4971 W)) hd.le
  have h_step_40671 : 0 ≤ ht (aux_sym_4971 W) := div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_step_12627 : 0 ≤ AuxNs1334 := Finset.sum_nonneg fun σ _ ↦ hm0 σ
  have aux_sym_5417 : log (K₀ + AuxNs1334 / d) ≤ log K₀ + log (1 + ht (aux_sym_4971 W)) := by
    rw [← log_mul (by linarith) (by linarith)]
    refine log_le_log (by positivity) ?_
    nlinarith
  have h_step_25190 : AuxNs1334 + h_step_54706 ≤ d * (6 * log C + 6 * (log K₀ + log (1 + ht (aux_sym_4971 W)))) := by
    nlinarith
  unfold naiveCurveHeightInternal weierstrassFinrankRingHomDef
  rw [← h_step_47906]
  change logMinDisc_2 W + AuxNs1334 / d ≤ _
  have : (AuxNs1334 + h_step_54706) / d ≤ 6 * log C + 6 * (log K₀ + log (1 + ht (aux_sym_4971 W))) :=
    (div_le_iff₀ hd).mpr (by linarith)
  rw [add_div] at this
  linarith

end AuxNs3019
