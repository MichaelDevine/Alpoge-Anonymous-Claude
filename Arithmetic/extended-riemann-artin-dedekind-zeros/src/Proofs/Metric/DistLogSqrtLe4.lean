module

public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Measure.MeasureZmodDist61
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodLog25
public import Proofs.Measure.MeasureZmodLogLe10
public import Proofs.General.ExpLogLe19
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_sqrt_le_lem_41 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ ζ ζ' : ∀ α, ZmodDistLogStruct2 w sc (q α) (aux_sym_9581 h η P α),
      aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_15061, C₀, hS⟩ := log_le_lem_850 hH
  refine ⟨h_step_15061, C₀, 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hS ce hce
  refine ⟨max c₁ 6000, ?_⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq ζ ζ'
  have hΘ : 100 ≤ Θ := s.step.ge
  have aux_sym_7601 : Θ ^ 6000 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith) (le_max_right c₁ 6000)).trans s.step.pow_le
  have hsup := (hc₁ (w := w) (U := sc.T / 4) hx (AuxNs3481.mono hx (le_max_left _ _) le_rfl le_rfl s) hm le_rfl).1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hT : (0 : ℝ) < sc.T := by linarith
  have aux_sym_805 : ∀ α, aux_sym_7087 (ζ α).toAuxStruct302 (ζ' α).toAuxStruct302 (2 / sc.T) := by
    intro α
    have hb : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
      have := s.step.aux_sym_4386
      linarith
    obtain ⟨Q, h_step_17208, hQq, h_step_18382, h_step_49029, h_step_7095⟩ :=
      AuxNs6707.aux_lem_4358 hΘ aux_sym_7601 hb (q α) (NeZero.pos (q α)) (hq α)
    haveI : NeZero Q := ⟨h_step_17208.ne'⟩
    obtain ⟨J⟩ := (hsup (P α) (hP α)).1 Q h_step_18382 h_step_7095
    exact aux_sym_7357.of_log_lem_32 hQq h_step_49029 J (ζ α) (ζ' α)
  have h2 : 2 / sc.T ≤ η := by
    have hη := s.step.aux_sym_10092
    have h_step_8675 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans aux_sym_7601
    have h1 : 1 ≤ η * Θ := by
      have h := mul_le_mul_of_nonneg_left s.step.eta hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at h
    rw [div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left h_step_8675 hη.le, mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Θ)]
  intro X hX
  refine (aux_sym_7087.aux_decl_151 aux_sym_805 X hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

theorem log_sqrt_le_lem_64 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η P α)) (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (aux_sym_9581 h η P α)),
      aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_15061, C₀, C, hC, H⟩ := log_sqrt_le_lem_41 hH
  obtain ⟨h_step_47002, H₁⟩ := aux_le_lem_7664 0
  refine ⟨max h_step_15061 h_step_47002, C₀, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc⟩ := H ce (le_of_max_le_left hce)
  obtain ⟨c₂, hc₂⟩ := H₁ ce (le_of_max_le_right hce)
  refine ⟨max (max c c₂) 6000, ?_⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq J ζ
  have hT := (hc₂ hx (AuxNs3481.mono hx (le_trans (le_max_right c c₂) (le_max_left _ _)) (Nat.zero_le _) le_rfl s)).1
  have hΘ : 100 ≤ Θ := s.step.ge
  have aux_sym_7601 : Θ ^ 6000 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (le_max_right _ _)).trans s.step.pow_le
  have h_step_4520 := (AuxNs6707.aux_le_lem_1376 hΘ aux_sym_7601).1
  have hcell : ∀ α, ∃ h_step_10285 : ZmodDistLogStruct2 w sc (q α) (aux_sym_9581 h η P α), h_step_10285.toAuxStruct302 = (J α).toAuxStruct96.toAuxStruct302 := by
    intro α
    obtain ⟨h_step_10285, h₀, _⟩ := aux_sym_7357.eq_of_log_nnreal_lem_2 hT ((hq α).trans h_step_4520) (J α)
    exact ⟨h_step_10285, h₀⟩
  choose h_step_10285 h_step_48321 using hcell
  have key := hc hx (AuxNs3481.mono hx (le_trans (le_max_left c c₂) (le_max_left _ _)) le_rfl le_rfl s) hm hP hq h_step_10285 ζ
  simpa only [h_step_48321] using key

theorem log_sqrt_le_lem_86 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
    ∀ s : AuxStruct23 w sc h η P q D R o ε, aux_sym_1607 s.y ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ P m q _ D R o ε hx s hm hP hq ho h_step_52891 hε st
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.aux_sym_4392.fld_2143)
  have hη := s.step.aux_sym_10092
  have h_step_21851 : η ≤ 1 / 50 := s.step.aux_sym_6187.trans (by norm_num)
  have hR : 0 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by positivity
  by_cases hU : ∃ X : aux_sym_1797 → Box q, AuxNs2909 X
  · obtain ⟨X, hX⟩ := hU
    rw [aux_eq_lem_14495 _ X hX]
    have hBc := (aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX
    have h_step_20234 : ∀ α, (st.ζ α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun o => X o α) :=
      fun α => ⟨(st.ζ α).fix _ (hBc.1 α), (st.ζ α).mean _ (hBc.1 α)⟩
    have P' : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (st.ζ α).toAuxStruct302).Y X) ^ 2 = ∑ α, aux_sym_2804 ((st.ζ α).Y fun o => X o α) ^ 2 := by
      rw [← aux_sym_2604]
      simp only [← aux_sym_2604]
      exact aux_sym_7357.aux_sym_7504.finset_sum_eq_lem_75 hBc.2 h_step_20234 h_step_20234
    have aux_sym_9572 : 1 / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hT
    have aux_sym_805 : ∀ α, aux_sym_2804 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
      intro α
      have e1 := (abs_le.1 ((st.good α).aux_sym_9005 _ (hBc.1 α))).2
      have e2 := AuxNs259.MeasureZmodNs34.aux_le_lem_9049 (n := sc.n) hh hη h_step_21851 hm (hP α)
      linarith
    have hpi : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (st.ζ α).toAuxStruct302).Y X) ^ 2 ≤ ((m : ℝ) + 1) * Fintype.card σ := by
      rw [P']
      calc ∑ α, aux_sym_2804 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
            Finset.sum_le_sum fun α _ => aux_sym_805 α
        _ = ((m : ℝ) + 1) * Fintype.card σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hsq : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (st.ζ α).toAuxStruct302).Y X) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card σ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpi)
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt sc.n + 1 := by
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc.n)
      have aux_sym_1930 := Real.sqrt_nonneg (sc.n : ℝ)
      have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((Real.sqrt sc.n + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt sc.n + 1 := Real.sqrt_sq (by positivity)
    have hd := st.aux_sym_3679 X hX
    have h_step_35581 : aux_sym_2804 (st.y.Y X) ≤ dist (st.y.Y X) ((AuxStruct302.aux_decl_151 fun α => (st.ζ α).toAuxStruct302).Y X) +
        aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (st.ζ α).toAuxStruct302).Y X) := dist_triangle _ _ _
    have hs0 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hs0]
  · unfold aux_sym_1607
    rw [dif_neg hU]
    exact hR

theorem card_le_lem_295 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {m : ℕ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    ∀ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α) ≤ m := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ P m hx s hm hP α
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.aux_sym_4392.fld_2143)
  exact AuxNs259.MeasureZmodNs34.aux_le_lem_9049 hh s.step.aux_sym_10092 (s.step.aux_sym_6187.trans (by norm_num)) hm (hP α)

end aux_sym_10207.AuxNs200.AuxNs1625
