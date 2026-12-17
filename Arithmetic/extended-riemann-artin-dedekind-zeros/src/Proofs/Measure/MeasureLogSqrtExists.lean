module
public import Proofs.Measure.MeasureLogSqrtDefs3
public import Proofs.Measure.MeasureLogSqrt22
public import Proofs.Measure.MeasureLogSqrtLe6
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777

theorem AuxStruct23.nnreal_exists_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : AuxStruct23 w sc h η P q D R o ε) :
    ∃ s' : AuxStruct23 w sc h η P q' D R o ε, ∀ (p : σ → ℕ → ℝ → ℝ≥0) (lo U δ : ℝ),
      aux_sym_7357.AuxNs6750 sc p s.y lo U δ → aux_sym_7357.AuxNs6750 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ _ h => h⟩

theorem aux_lem_10242 (hH : aux_sym_9833.expNnrealDef_4) (hL : logSqrtNnrealDef_2 hH) : logSqrtCardDef_3 := by
  obtain ⟨aux_sym_9065, h_step_27821⟩ := log_sqrt_exists_lem hH hL
  obtain ⟨aux_sym_2847, h_step_30675⟩ := log_exists_lem
  obtain ⟨cS, hSc⟩ := aux_lem_23914
  intro c₁
  obtain ⟨c₂, c, hnum⟩ := finset_list_le_lem_3 aux_sym_9065 aux_sym_2847 cS (max c₁ (4 * aux_sym_9065 + 20)) (le_max_right _ _)
  refine ⟨max c₂ c₁, c, ?_⟩
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc hm h_step_3053 hf hee he0 hG aux_sym_3898 h_step_972 h_step_2717 hρ h_step_4308 hE hε
    h_step_6475 ho hq aux_sym_1439 hlo h_step_2772 hU hδ aux_sym_3777 h_step_55400 h_step_15469 hsup h_step_32195 hM S
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have hG' : Θ ^ c₂ ≤ 2 ^ G := (Real.rpow_le_rpow_of_exponent_le h_step_36657 (le_max_left _ _)).trans hG
  have h_step_3024 : ε ≤ Θ ^ (-c₁) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_step_36657 (neg_le_neg (le_max_right _ _)))
  have hε' : ε ≤ Θ ^ (-c₂) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_step_36657 (neg_le_neg (le_max_left _ _)))
  have hc₁ : Θ ^ (-(max c₁ (4 * aux_sym_9065 + 20))) ≤ Θ ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le h_step_36657 (neg_le_neg (le_max_left _ _))
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) h_step_32195.aux_sym_4140.1
  have aux_sym_8602 : 0 ≤ h := by
    have h1 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    exact h1.trans h_step_32195.aux_sym_10381
  have aux_sym_7333 : (0 : ℝ) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := Real.sqrt_nonneg _
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ aux_sym_7357.aux_decl_302; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  ·
    have h_step_24708 : ∀ α : Λ × Fin (0 + 1), e' α.2 = e α.2 := fun α => by
      rw [Fin.fin_one_eq_zero α.2]; exact he0
    have hq' : (aux_sym_7643 0 e : Λ × Fin (0 + 1) → ℕ) = aux_sym_7643 0 e' := funext fun α => by simp only [aux_sym_7643, h_step_24708 α]
    obtain ⟨aux_sym_1292, h_step_50449⟩ := AuxStruct23.nnreal_exists_lem_3 hq' S
    have hD : logCardSumDef_2 h η 0 f e E ≤ logCardSumDef_2 h η 0 f e' (E + 1 / Θ) := by
      unfold logCardSumDef_2
      simp only [h_step_24708]
      have : 0 ≤ h * (Fintype.card (Λ × Fin (0 + 1)) : ℝ) * (1 / Θ) := by positivity
      nlinarith
    obtain ⟨aux_sym_8772, hy2⟩ := AuxStruct23.mono (D' := logCardSumDef_2 h η 0 f e' (E + 1 / Θ))
      (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (0 + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁)) hD
      (mul_le_mul_of_nonneg_right (hρ.trans (le_self_pow₀ h_step_36657 (by norm_num))) aux_sym_7333) (by have := inv_nonneg.mpr aux_sym_4786.le; linarith)
      h_step_3024 aux_sym_1292
    refine ⟨aux_sym_8772, fun h_step_40959 => ?_⟩
    rw [hy2]
    refine of_nnreal_lem_6 (by have : (0 : ℝ) ≤ Θ ^ 3 := (by positivity); linarith) ?_ (h_step_50449 _ _ _ _ h_step_40959)
    have : 0 ≤ Θ ^ 6 * (o + o₁ sc + Real.sqrt η) := by positivity
    linarith
  set ε₀ := max ε 0 with hε₀
  have h_step_43287 : ε₀ ≤ Θ ^ (-c₂) := max_le hε' (Real.rpow_nonneg h_step_23845.le _)
  have hyp : LogCardStruct3 c₂ c Θ w sc h η m f e e' G E ρ o ε₀ lo U δ zc :=
    ⟨hΘ, hm, h_step_3053, hf, hee, he0, hG', aux_sym_3898, h_step_972, h_step_2717, hρ, h_step_4308, hE, h_step_43287, h_step_6475, ho, hq, aux_sym_1439, hlo, h_step_2772, hU, hδ,
      aux_sym_3777, h_step_55400, h_step_15469, hsup, h_step_32195, hM⟩
  set e'' : ℕ → ℕ := fun s => if s ≤ m then e' s else e s with he''
  obtain ⟨L, h_step_8232, hV, hF, hsum⟩ := finset_list_le_lem (m := m) (G := G) (e := e) (e' := e'')
    (fun s hs => by simp only [he'', if_pos hs]; exact hee s hs)
    (by simp only [he'', if_pos (Nat.zero_le m)]; exact he0)
    (fun s hs => by simp only [he'', if_neg (show ¬ s ≤ m by omega)])
    (fun s hs => aux_sym_3898 s hs)
  have h_step_48132 : ∀ s ≤ m, e'' s = e' s := fun s hs => by simp only [he'', if_pos hs]
  have hsum' : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h_step_48132 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have N := hnum hm1 hyp h_step_8232 hsum'
  have h_step_54397 := h_step_27821 N.fld_278
  have h_step_2957 := h_step_30675 (h_step_47098 := o + sc.T⁻¹ / 4) N.log_fld_8
  obtain ⟨hK1, hK2, h_step_2971, aux_sym_2065, h_step_24722, h_step_16383, h_step_38289, h_step_42659, h_step_55443, h_step_44823, h_step_21808, h_step_38120⟩ := N.aux_sym_5069
  have h_step_1002 : nnrealDef_179 (1 : ℝ≥0) (auxDef_4878 m f) = auxDef_4878 m f := by
    funext α j k; simp [nnrealDef_179]
  obtain ⟨h_step_17913, h_step_2737⟩ := AuxStruct23.aux_eq_lem_14791 h_step_1002.symm S
  obtain ⟨aux_sym_8541, hy0⟩ := AuxStruct23.mono (D' := logCardSumDef_2 h η m f e E) (R' := ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))))
    (o' := o) (ε' := ε₀) le_rfl le_rfl le_rfl (le_max_left _ _) h_step_17913
  have h_step_28057 : ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * (((L.foldl aux_decl_454 e s : ℕ) : ℝ) - e s) =
      ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF, h_step_48132 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have h_step_4520 : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ ((L.foldl aux_decl_454 e α : ℕ) : ℝ) + 2 ≤ Θ + 2 := by
    intro α hα
    rw [hF, h_step_48132 α hα]
    exact N.aux_sym_7415 α hα
  obtain ⟨aux_sym_1292, h_step_50449⟩ := log_finset_mem_of_nnreal_lem h_step_54397 h_step_2957 N.aux_sym_3746 N.fld_2681 N.hG N.aux_sym_3256 h_step_8232 hV h_step_4520
    (A := 1) (by rw [NNReal.coe_one]; exact N.aux_sym_2818) le_rfl N.aux_sym_3481 (by rw [h_step_28057]; exact N.log_finset_fld)
    N.log_sqrt_fld_2 h_step_6475 N.sum_fld_9 (le_max_right _ _) N.sqrt_sum_fld hK1 hK2 h_step_24722 h_step_16383 h_step_38289 h_step_42659 h_step_2971 aux_sym_2065 le_rfl N.log_fld_20
    h_step_55443 h_step_44823 h_step_21808 h_step_38120 aux_sym_8541
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, A = 1 - 2 * (L.sum : ℝ≥0) * aux_sym_2703 Θ := ⟨_, rfl⟩
  have h_step_25218 : (A : ℝ) = 1 - 2 * L.sum * (aux_sym_2703 Θ : ℝ) := by rw [hA]; exact_mod_cast N.nnreal_sum_fld_3
  have h_step_37854 : 0 < (A : ℝ) := by rw [h_step_25218]; linarith [N.aux_sym_2818]
  have h_step_19507 : A ≠ 0 := by intro h0; rw [h0] at h_step_37854; simp at h_step_37854
  set κ : ℝ≥0 := A⁻¹ with hκ
  have h_step_8743 : κ * A = 1 := by rw [hκ]; exact inv_mul_cancel₀ h_step_19507
  have h_step_18673 : (κ : ℝ) * (1 - 2 * L.sum * aux_sym_2703 Θ) = 1 := by rw [← h_step_25218]; exact_mod_cast h_step_8743
  obtain ⟨h_step_41720, -, h_step_29245, aux_sym_9992, aux_sym_10732, aux_sym_6762, h_step_12782, fU, h_step_25467⟩ := N.nnreal_sum_fld_2 κ h_step_18673
  have h_step_24489 : nnrealDef_179 κ (nnrealDef_179 (1 - 2 * (L.sum : ℝ≥0) * aux_sym_2703 Θ) (auxDef_4878 m f)) = auxDef_4878 m f := by
    funext α j k; simp only [nnrealDef_179]; rw [← mul_assoc, ← hA, h_step_8743, one_mul]
  have aux_sym_1386 : ∀ α : Λ × Fin (m + 1), aux_sym_7643 m (L.foldl aux_decl_454 e) α = aux_sym_7643 m e' α := by
    intro α; simp only [aux_sym_7643, hF]; rw [h_step_48132 α.2 (Nat.lt_succ_iff.mp α.2.isLt)]
  have h_step_7959 : ∀ α : Λ × Fin (m + 1), Real.log (aux_sym_7643 m (L.foldl aux_decl_454 e) α) = Real.log (2 ^ e' α.2) := by
    intro α; rw [aux_sym_1386]; simp [aux_sym_7643]
  have h_step_38926 : (κ : ℝ) ≤ 2 := by
    have h1 : (κ : ℝ) * (1 / 2) ≤ (κ : ℝ) * (1 - 2 * L.sum * aux_sym_2703 Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [N.aux_sym_2818]) κ.coe_nonneg
    linarith
  have h_step_21746 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h_step_28278 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have h3 : (3 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      have h_step_54981 : (3 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [← h_step_28278] at h_step_54981
      exact h_step_54981.trans (Real.rpow_le_rpow (by positivity) h_step_32195.aux_sym_4140.1 (by norm_num))
    linarith
  have hU₁ : U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U := by
    have : 0 ≤ (L.sum : ℝ) * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) := by
      positivity
    linarith
  obtain ⟨aux_sym_8772, -, h_step_6177⟩ := hSc (k₀ := 0) (k₁ := logDef_54 η) (lo := lo)
    (U := U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)))
    (zc := zc) (z := (Θ + 2) * Real.log 2 + 1) (S := (h * sc.T) ^ 3) (S₁ := sc.T ^ 2) (h_step_27043 := (sc.T ^ 2)⁻¹) κ
    h_step_32195.aux_sym_4140 h_step_29245 (AuxNs2680.mono (by linarith) hsup) N.nnreal_sum_fld
    (fun α => by rw [h_step_7959]; exact N.log_fld_31 _ (Nat.lt_succ_iff.mp α.2.isLt))
    (fun α => by rw [h_step_7959]; exact N.aux_sym_6386 _ (Nat.lt_succ_iff.mp α.2.isLt))
    N.fld_278.fld_935 N.fld_278.aux_sym_7790 N.fld_278.rat (N.log_sqrt_fld_2.trans N.fld_278.fld_2274) N.fld_278.card_fld_9
    (by simpa only [h_step_28057] using N.aux_sym_7876) (fun α => by rw [h_step_7959]; exact N.aux_sym_2186 _ (Nat.lt_succ_iff.mp α.2.isLt)) N.log_fld_66 h_step_15469
    (by linarith [hyp.aux_sym_2393]) (fun α => by rw [h_step_24489]; exact N.fld_905 α) h_step_41720 h_step_21746 Fintype.card_pos aux_sym_1292
  obtain ⟨aux_sym_8140, h_step_40754⟩ := AuxStruct23.aux_eq_lem_14791 h_step_24489 aux_sym_8772
  obtain ⟨h_step_51988, h_step_860⟩ := AuxStruct23.nnreal_exists_lem_3 (q' := aux_sym_7643 m e') (funext aux_sym_1386) aux_sym_8140
  obtain ⟨h_step_7244, h_step_12382⟩ := AuxStruct23.mono (D' := logCardSumDef_2 h η m f e' (E + 1 / Θ))
    (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁))
    (by simpa only [h_step_28057] using aux_sym_9992) aux_sym_10732 aux_sym_6762 (h_step_12782.trans hc₁) h_step_51988
  refine ⟨h_step_7244, fun h_step_40959 => ?_⟩
  have h0 : aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 1 (auxDef_4878 m f))) aux_sym_8541.y lo U δ := by
    rw [hy0, h_step_2737, h_step_1002]; exact h_step_40959
  have h1 := h_step_50449 δ h0
  have h2 := h_step_6177 _ h1
  rw [← h_step_40754, h_step_24489] at h2
  have h4 := h_step_860 _ _ _ _ h2
  rw [← h_step_12382] at h4
  exact of_nnreal_lem_6 fU (h_step_25467 δ hδ) h4

end aux_sym_10207.AuxNs5455
