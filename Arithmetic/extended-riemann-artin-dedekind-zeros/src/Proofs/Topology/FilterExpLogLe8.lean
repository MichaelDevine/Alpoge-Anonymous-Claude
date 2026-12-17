module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogNnreal3
public import Proofs.General.ExpLogSqrt5
public import Proofs.Metric.DistNnrealLe8
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodExpBijective
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist15
public import Proofs.Measure.MeasureZmodDistEq4
public import Proofs.Topology.FilterExpLogLe14

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

private theorem aux_le_lem_2796 {n aux_sym_4378 h_step_48776 aux_sym_9989 h_step_4615 c cS : ℝ} (hn : 2 ≤ n) (hT : 0 ≤ h_step_48776) (h_step_13127 : 0 ≤ cS) (hc : 3 * cS ≤ c)
    (h_step_7475 : c * h_step_48776 ≤ aux_sym_9989) (h_step_3798 : aux_sym_9989 ≤ h_step_4615) (hlo : 3 * n * aux_sym_4378 ≤ h_step_4615) : (n + 2) * aux_sym_4378 + cS * h_step_48776 ≤ h_step_4615 := by
  have h1 : 3 * cS * h_step_48776 ≤ c * h_step_48776 := mul_le_mul_of_nonneg_right hc hT
  have h2 : 0 ≤ cS * h_step_48776 := mul_nonneg h_step_13127 hT
  rcases le_or_gt 0 aux_sym_4378 with hY | hY
  · have h3 : (n + 2) * aux_sym_4378 ≤ 2 * n * aux_sym_4378 := by nlinarith
    nlinarith
  · have h3 : (n + 2) * aux_sym_4378 ≤ 0 := by nlinarith
    nlinarith

private theorem of_log_lem_29 {η : ℝ} (hη : 0 < η) {m i kl aux_sym_2565 : ℕ} (hm : 1 ≤ m) (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) :
    (auxDef_12788 η m i).AuxNs149 m (-(kl : ℤ)) aux_sym_2565 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · intro j j' hjj'
    simp only [auxDef_12788]
    split_ifs
    · simp only [AuxNs259.aux_sym_165]
      apply Real.toNNReal_le_toNNReal
      have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have : ((i : ℝ) + j) / m ≤ ((i : ℝ) + j') / m := by gcongr
      linarith
    · exact le_rfl
  · simp only [auxDef_12788]
    split_ifs
    · simp only [AuxNs259.aux_sym_165]
      apply Real.toNNReal_le_one.mpr
      have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · simp only [auxDef_12788]
    split_ifs
    · simp only [AuxNs259.aux_sym_165]
      apply Real.toNNReal_eq_zero.mpr
      have : (m : ℝ) ≤ (i : ℝ) + j := by
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    · rfl
  · have hb : AuxNs259.expDef_75 η k := by
      by_contra hk
      exact aux_sym_8036 (by simp [auxDef_12788, hk])
    obtain ⟨h1, h2⟩ := hb
    have aux_sym_6142 : (0 : ℤ) ≤ k := by
      by_contra hk
      have aux_sym_6640 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have : Real.exp (k * η) < 1 := by
        have h0 : Real.exp (k * η) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        rwa [Real.exp_zero] at h0
      linarith
    refine ⟨le_trans (by simp) aux_sym_6142, ?_⟩
    have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact h2
    have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have aux_sym_10106 : Real.log 2 / η ≤ (aux_sym_2565 : ℝ) := by rw [h_step_22961]; exact Nat.le_ceil _
    have h7 : (k : ℝ) < (aux_sym_2565 : ℝ) := by linarith
    exact_mod_cast h7


theorem log_le_lem_823 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : AuxStruct302 w (aux_sym_5838.Box fun _ : AuxStruct196 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      AuxNs243 y R' D o → AuxNs462 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e₁) →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) (aux_decl_105 1 (fun _ : AuxStruct196 κ m => q) y)
        (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + aux_decl_302 sc 2) := by
  obtain ⟨h_step_35748, hS⟩ := AuxNs6398.FilterExpNs.log_le_lem_87 hH
  refine ⟨h_step_35748, fun ce hce => ?_⟩
  obtain ⟨cS, h_step_8751, hsup⟩ := hS ce hce
  refine ⟨1, max (max h_step_8751 (3 * cS)) 3000, fun C c hC hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hSt W q q₁ _ _ _ h_step_31419 hqW h_step_10218 _ y R' D o U δ e₁ Λ e _ _ _ _ _ _ _ _ _ _
    aux_sym_8118 aux_sym_3777 _ _ h_step_40959 _
  have h_step_17314 := hsup C c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) B x w sc h η ε Θ m κ kl aux_sym_2565
    N R hSt
  clear hsup hS
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_13127 : 3 * cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_step_16016 : (100 : ℝ) ≤ Θ := hSt.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have aux_sym_5406 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 hc3) hSt.fld_2450
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) aux_sym_5406
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ (1 / 1000 : ℝ) with hs
  have h_step_49251 : Θ ^ 3 ≤ s := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [hs, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact aux_sym_5406
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ h_step_36657) h_step_49251
  have h_step_53037 : s ≤ sc.T / 4 := by
    have hTs : sc.T = s ^ 1000 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    have h4 : (4 : ℝ) ≤ s :=
      le_trans (le_trans (by linarith : (4 : ℝ) ≤ Θ) (le_self_pow₀ h_step_36657 (by norm_num))) h_step_49251
    have : s * 4 ≤ s ^ 1000 := by
      calc s * 4 ≤ s * s ^ 999 := mul_le_mul_of_nonneg_left (le_trans h4 (le_self_pow₀ hs1 (by norm_num)))
            (by linarith)
        _ = s ^ 1000 := by ring
    rw [hTs]
    linarith
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hSt.aux_sym_4392.fld_2143
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    exact le_trans (Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_23650)) hSt.log_fld_11
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_7507 : 620 * Θ ≤ Θ ^ 3 := by
    have h2 : (620 : ℝ) ≤ Θ ^ 2 := by nlinarith
    calc 620 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = Θ ^ 3 := by ring
  have hσ : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ s := by
    have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hκ : (κ : ℝ) ≤ Θ := hSt.fld_1792
    have hm : (m : ℝ) + 1 ≤ 2 * Θ := by have := hSt.fld_2815; linarith
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ hm (by positivity) (by linarith)
    have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 := by
      calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
        _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Θ ^ 3 := by ring
    linarith
  have hUT : U + 30 * Real.log sc.T ≤ s := by linarith
  have h_step_51167 : Real.log N + 30 * Real.log sc.T ≤ U := by
    have := hSt.aux_sym_9794
    linarith
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_step_23624 : (q : ℝ) * sc.T ^ 4 ≤ N := by
    have h1 : (q : ℝ) * sc.T ^ 4 ≤ q * sc.T ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) aux_sym_2439
    have h2 : (W : ℝ) ≤ W * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901
    linarith
  have h_step_16341 : sc.T ^ c ≤ (N : ℝ) := by
    have hε : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hSt.ε_pos]
      have : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have := hSt.aux_sym_4997
      linarith
    have h_step_9480 : (1 : ℝ) ≤ κ := by
      have : 1 ≤ κ := by
        rw [hSt.fld_690]
        apply Nat.one_le_iff_ne_zero.mpr
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        have : (0 : ℝ) < ε⁻¹ ^ 2 := by have := hSt.ε_pos; positivity
        linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hSt.m_pos
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hε
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_9480 hm1)
    have h3 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    calc sc.T ^ c = 1 * sc.T ^ c := (one_mul _).symm
      _ ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N := hSt.aux_sym_3267
  have h_step_33088 : (c : ℝ) * Real.log sc.T ≤ Real.log N := by
    have aux_sym_6804 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h_step_16341
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_step_16341
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.fld_220
  refine aux_sym_7357.log_of_zmod_card_lem hSt.aux_sym_4140 hσ hUT (fun _ => h_step_23624) (fun _ => h_step_51167) y ?_ h_step_40959
  intro Q _ hQ h_step_37700 α
  have h_step_17494 := hQ α
  obtain ⟨hlo, hhi⟩ := h_step_37700 α
  have h_step_17208 : (0 : ℝ) < Q α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Q α)))
  have h_step_3798 : (N : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h_step_17494
  have h_step_6634 : Real.log N ≤ Real.log (Q α) :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) h_step_16341) h_step_3798
  have h_step_18985 : (3 * cS : ℝ) ≤ c := by exact_mod_cast h_step_13127
  refine (h_step_17314 (auxDef_12788 η m α.2) (of_log_lem_29 hSt.hη hSt.m_pos hSt.log_fld_28)).1 (Q α) ?_ (by linarith)
  exact aux_le_lem_2796 hn2 h_step_31917 (Nat.cast_nonneg _) h_step_18985 h_step_33088 h_step_6634 hlo

end aux_sym_10207.Base.AuxNs206
