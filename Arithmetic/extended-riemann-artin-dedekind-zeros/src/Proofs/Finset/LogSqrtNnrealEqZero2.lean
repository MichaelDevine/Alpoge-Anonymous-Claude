module
public import Proofs.General.ExpLogSqrt5
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Finset.LogSqrtNnrealEqZero
public import Proofs.General.ExpLogSqrt6
public import Proofs.Finset.ExpLogSqrtLe5
public import Proofs.Finset.ExpLogSqrtNonempty
public import Proofs.Finset.ExpLogSqrtNeZero
public import Proofs.General.NnrealEq11
public import Proofs.Measure.MeasureZmodDist44
public import Proofs.Metric.ZmodDistSqrtNonempty
public import Proofs.General.ExpLogNnrealNeZero
public import Proofs.Finset.ExpLogNnrealEq5
public import Proofs.General.LogSqrtNnrealEqZero
public import Proofs.Finset.ExpLogNnrealEq
public import Proofs.Finset.ExpLogNnreal11
public import Proofs.General.AuxLemmas1411

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259.ExpLogNs26

open Classical

set_option maxHeartbeats 800000 in
theorem log_sqrt_eq_zero_lem_3 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce →
    ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∃ c : ℕ,
    ∀ (c' : ℕ) (aux_sym_2554 A₁ β B x η : ℝ) (n m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ) (w : AuxNs1686) (sc : AuxStruct286)
      (h E ρ o ε U δ : ℝ),
    c ≤ c' → AuxNs4777.LogStruct9 ce c' B x sc h → sc.n = n → 0 < β → β ≤ 1 / 500 → AuxNs6111 η f → expDef_78 cp m η f →
    (∀ ℓ k, f ℓ k ≤ m) → e₀ ≤ side → 0 ≤ E → 0 ≤ ε → 0 ≤ δ → 0 ≤ o →
    ExpLogSqrtStruct C aux_sym_2554 A A₁ cp c x η n m ⌊cp * m / 2⌋₊ (Fintype.card Λ) side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
      ⌊Real.log (x ^ (-A₁)) / η⌋ h_step_39495 h_step_52831 h_step_9651 h_step_42305 sc.T h sc.Y E ρ o ε U δ →
    auxDef_14228 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : AuxNs5245 w sc h η β ⌊cp * m / 2⌋₊ (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'')) (2 ^ eq₂) (2 ^ e₃)
        (auxDef_1510 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * logSumDef_5 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
          aux_sym_2554 * h * Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (aux_sym_2554 * ⌊cp * m / 2⌋₊ * Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (3 * sc.n * Real.log sc.Y) (U / 2) (aux_sym_2554 * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''), ZmodDistLogStruct2 w sc (2 ^ eq₂) ((auxDef_1510 f α).aux_sym_3831 h η),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
        aux_sym_7087 S.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
          ((aux_sym_2554 * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')))) := by
  obtain ⟨h_step_47002, hK⟩ := log_card_eq_zero_lem_3 hH
  obtain ⟨h_step_53793, hU⟩ := log_sqrt_le_lem_45 hH hT
  obtain ⟨h_step_40920, hS⟩ := exp_log_le_lem_33 hH
  obtain ⟨h_step_37877, hM⟩ := exp_log_le_lem_49 hH
  refine ⟨max (max h_step_47002 h_step_53793) (max h_step_40920 h_step_37877), fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK⟩ := hK ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce) cp hcp
  obtain ⟨C₂, hC₂, hU⟩ := hU ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C₃, h_step_28926, hS⟩ := hS ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨C₄, h_step_30400, hM⟩ := hM ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _)), fun A hA => ?_⟩
  obtain ⟨c₁, hK⟩ := hK (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₂, hU⟩ := hU (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_left _ _)) A hA
  obtain ⟨c₃, hS⟩ := hS (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c₄, hM⟩ := hM (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro c' aux_sym_2554 A₁ β B x η n m Λ _ _ _ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' h_step_39495 h_step_52831 h_step_9651 h_step_42305 w sc h E ρ o ε U δ
    hc' h_step_55044 hn hβ h_step_10953 h_step_38639 h_step_844 hfm he₀ hE hε hδ ho hN h_step_37007
  subst hn
  have aux_sym_9197 : (1 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have aux_sym_9176 : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := by linarith
  have hx1 : 1 ≤ x := hN.fld_157
  have h_step_49552 : (100 : ℝ) ≤ sc.T := hN.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := hN.fld_2143
  have h_step_25833 : 0 < η := hN.fld_2543.aux_sym_10092
  have h_step_21851 : η ≤ 1 / 10000 := hN.fld_2543.aux_sym_6187
  have h_step_10141 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_14040 : (0 : ℝ) ≤ (max (max c₁ c₂) (max c₃ c₄) : ℕ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_10141
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_42479 : AuxNs4777.LogStruct9 ce (max (max c₁ c₂) (max c₃ c₄)) B x sc h := aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx1 hc' h_step_55044
  have hr1 : 1 ≤ ⌊cp * m / 2⌋₊ := hN.fld_215
  have hrm : ⌊cp * m / 2⌋₊ < m := hN.aux_sym_1154
  have hmn : m ≤ sc.n := hN.aux_sym_2600
  have h_step_41247 : expDef_21 η m (fun α : AuxNs5398 m ⌊cp * m / 2⌋₊ Λ => auxDef_4350 f α) := aux_lem_31760 h_step_844 hfm
  have h_step_16734 : m ≤ ((Fin.last m : Fin (m + 1)) : ℕ) + ⌊cp * m / 2⌋₊ := by simp
  haveI h_step_3813 : Nonempty (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ) := ⟨⟨(Classical.arbitrary Λ, Fin.last m), h_step_16734⟩⟩
  have hN₀ : 1 ≤ N₀ := hN.fld_1744
  have h_step_42222 : Nonempty (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) := by
    obtain ⟨k⟩ := h_step_3813
    exact ⟨(k, ⟨0, hN₀⟩)⟩
  obtain ⟨S₁⟩ := hK (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_left _ _)) h_step_39495 B x w sc h η
    sc.n m ⌊cp * m / 2⌋₊ Λ f e₀ side N₀ κ E ρ o ε U δ h_step_42479 hx1 rfl
    (aux_lem_19225 hN.fld_2543 rfl le_rfl (by simp [Fintype.card_prod]))
    (by have := hN.clog; have : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _; linarith)
    hN.aux_sym_7422 hrm hmn h_step_38639 hfm hN.aux_sym_3267 hN.aux_sym_9794 he₀ hN.log_fld_4 hN.fld_2080 hN.log_fld hE hN.aux_sym_3809 hN.fld_1432 hε hN.aux_sym_4997
    ho hN.aux_sym_3641 hδ hN.aux_sym_9825 hN.aux_sym_2393 h_step_37007
  have h_step_46471 : Fintype.card ((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [Fintype.card_prod, Fintype.card_prod, card_eq_lem_42 m _ Λ hrm, Fintype.card_fin, Fintype.card_fin]
  have h_step_15793 : (Fintype.card ((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [h_step_46471]; push_cast; ring
  have hX₁ : 0 ≤ X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε := by
    unfold X₁
    have h1 : 0 ≤ ε * (sc.n : ℝ) * ((side : ℝ) * Real.log 2) ^ 2 := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) sc.n); positivity
    exact mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) (by nlinarith [sq_nonneg (sc.n : ℝ)])
  have h_step_1697 := card_sum_le_lem_3 (fun α : (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => aux_sym_2427.aux_decl_583 (auxDef_4350 f α.1.1))
    (fun α j k => aux_le_lem_2208 _ j k) h_step_25833 h_step_21851 m
  have h_step_23916 : 0 ≤ ∑ α : (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f α.1.1)) η m 0 (logDef_54 η) :=
    Finset.sum_nonneg fun α _ => aux_le_lem_7761 _ h_step_25833.le _ _ _
  have h_step_49748 : (1 : ℝ) ≤ h_step_39495 := by linarith [hN.fld_2543.ge]
  have h_step_35146 : (1 : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := le_trans (one_le_pow₀ h_step_49748) hN.aux_sym_3267
  have h_step_5815 : expDef_21 η m (fun α : (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => auxDef_4350 f α.1.1) := by
    unfold expDef_21 at h_step_41247 ⊢
    exact ⟨fun α k => h_step_41247.1 α.1.1 k, fun α k => h_step_41247.2 α.1.1 k⟩
  have h_step_20191 : (0 : ℝ) ≤ side * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) aux_sym_7560
  obtain ⟨S₂⟩ := hU (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_left _ _)) h_step_52831 B x w sc h η m ⌊cp * m / 2⌋₊ (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) κ
    (fun α => auxDef_4350 f α.1.1) (x ^ (-A₁)) side eq' e₁ _ _ _ _ _ _ (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)
    h_step_42479 hx1 (aux_lem_19225 hN.fld_153 rfl le_rfl h_step_46471.le) hN.clog hN.fld_2296 hr1 hrm.le (by exact_mod_cast hmn)
    h_step_5815 h_step_42222 (Real.rpow_pos_of_pos (by linarith) _) hN.fld_2018 hN.fld_352 hN.fld_690
    hN.side_eq hN.fld_904 hN.log_fld_45 hN.fld_1316 hN.fld_444 hN.fld_487 hN.fld_82
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_step_49748 aux_sym_9176) h_step_35146) hN.R₁
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_step_23916) h_step_20191)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hX₁))
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_1697 (by linarith : (0 : ℝ) ≤ h)) h_step_20191
      have h2 := hN.D₁
      rw [h_step_15793] at h1 ⊢
      linarith)
    hX₁ le_rfl
    (by unfold aux_sym_6372; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg aux_sym_4786 _))
    hN.fld_2867 (add_nonneg (mul_nonneg aux_sym_9176 hε) h_step_1806) hN.fld_799 (add_nonneg (mul_nonneg aux_sym_9176 hδ) h_step_1806) hN.log_fld_36
    (by linarith [hN.aux_sym_2393]) S₁
  have h_step_8728 : 0 ≤ aux_sym_6372 N₀ κ sc.T o := by
    unfold aux_sym_6372; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg aux_sym_4786 _)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, Nat.cast_zero] at h_step_35146; linarith
  have h_step_20038 : Nonempty ((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) := by
    obtain ⟨g⟩ := h_step_42222
    exact ⟨(g, ⟨0, hκ⟩)⟩
  have h_step_39689 : (0 : ℝ) ≤ h_step_52831 := by linarith [hN.fld_153.ge]
  have h_step_11682 : Fintype.card (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, h_step_46471, Fintype.card_fin]
  have h_step_7409 : (Fintype.card (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_step_11682]; push_cast; ring
  have h_step_21604 := card_sum_le_lem_3 (fun α : ((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1) => nnrealDef_104 ⌊cp * m / 2⌋₊ (auxDef_4350 f α.1.1.1) α.2)
    (fun α j k => (aux_lem_24343 hr1 (h_step_41247.1 α.1.1.1) (aux_ne_zero_lem_378 h_step_25833 h_step_41247 α.1.1.1) α.2).2.1 j k) h_step_25833 h_step_21851 m
  have h_step_9539 : 0 ≤ ∑ α : ((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1),
      aux_sym_2427.wt (nnrealDef_104 ⌊cp * m / 2⌋₊ (auxDef_4350 f α.1.1.1) α.2) η m 0 (logDef_54 η) :=
    Finset.sum_nonneg fun α _ => aux_le_lem_7761 _ h_step_25833.le _ _ _
  have h_step_49382 : 0 ≤ aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) := by unfold aux_sym_3095; exact mul_nonneg aux_sym_9176 (by positivity)
  have heq : (0 : ℝ) ≤ eq' * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) aux_sym_7560
  have h_step_9951 : (0 : ℝ) ≤ (max (max C₁ C₂) (max C₃ C₄)) * sc.n := mul_nonneg aux_sym_9176 (Nat.cast_nonneg _)
  obtain ⟨S₃⟩ := hS (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_right _ _)) h_step_9651 B x w sc h η m ⌊cp * m / 2⌋₊ ((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ)
    (fun α => auxDef_4350 f α.1.1) N' eq' e₁ e₁' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε))
    h_step_42479 hx1 (aux_lem_19225 hN.fld_1246 rfl le_rfl h_step_11682.le) hN.clog hN.log_fld_54 hr1 (by exact_mod_cast hmn)
    (by exact_mod_cast hrm.le.trans hmn) h_step_5815 h_step_20038 hN.fld_2185 hN.exp_fld_9 hN.fld_2608 hN.N'_le
    hN.fld_590 hN.fld_2366 hN.fld_2490 hN.fld_1021 hN.fld_1120 hN.fld_724 hN.fld_1080 hN.log_fld_33 hN.log_fld_27
    (Real.one_le_rpow (by linarith [hN.fld_153.ge]) aux_sym_9176) hN.R₂
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_step_9539) heq)
      (mul_nonneg (mul_nonneg (mul_nonneg aux_sym_9176 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hX₁ (by positivity))))
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hN.D₂
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_21604 (by linarith : (0 : ℝ) ≤ h)) heq
      rw [h_step_7409] at h1 ⊢
      unfold aux_sym_3095
      linarith)
    h_step_49382 (le_of_eq (by unfold aux_sym_3095; ring))
    (add_nonneg (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728) (Real.rpow_nonneg aux_sym_4786 _)) hN.fld_1232
    (add_nonneg (add_nonneg (mul_nonneg aux_sym_9176 (add_nonneg (mul_nonneg aux_sym_9176 hε) h_step_1806))
      (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728)) (Real.rpow_nonneg h_step_39689 _)) hN.aux_sym_6644 hN.log_fld_62
    (add_nonneg (add_nonneg (mul_nonneg aux_sym_9176 (add_nonneg (mul_nonneg aux_sym_9176 hδ) h_step_1806))
      (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728)) (Real.rpow_nonneg h_step_39689 _))
    (by linarith [hN.log_fld_10]) (by linarith [hN.aux_sym_2393])
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728)) h_step_1806)
    (div_nonneg aux_sym_9176 aux_sym_4786) (by norm_num) (by linarith [hN.fld_1063]) S₂
  have h_step_12177 : (1 : ℝ) ≤ h_step_9651 := by linarith [hN.fld_1246.ge]
  have h_step_25149 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_step_12177 (by positivity)) hN.fld_2608
  have h_step_38428 : 0 < N' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at h_step_25149; linarith
  have h_step_40624 : Nonempty (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') := by
    obtain ⟨g⟩ := h_step_20038
    exact ⟨(g, ⟨0, h_step_38428⟩)⟩
  have h_step_13372 : Fintype.card ((((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_step_46471, Fintype.card_fin, Fintype.card_fin]
  have h_step_37089 : (Fintype.card ((((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_step_13372]; push_cast; ring
  have h_step_11705 := card_sum_le_lem_3 (fun α : (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1) =>
      nnrealDef_143 (nnrealDef_104 ⌊cp * m / 2⌋₊ (auxDef_4350 f α.1.1.1.1) α.2) (1 / 2))
    (fun α j k => le_trans tsub_le_self
      ((aux_lem_24343 hr1 (h_step_41247.1 α.1.1.1.1) (aux_ne_zero_lem_378 h_step_25833 h_step_41247 α.1.1.1.1) α.2).2.1 j k)) h_step_25833 h_step_21851 m
  have h_step_50132 : 0 ≤ ∑ α : (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
      aux_sym_2427.wt (nnrealDef_143 (nnrealDef_104 ⌊cp * m / 2⌋₊ (auxDef_4350 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (logDef_54 η) :=
    Finset.sum_nonneg fun α _ => aux_le_lem_7761 _ h_step_25833.le _ _ _
  have h_step_51461 : 0 ≤ aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    unfold aux_sym_3095 at h_step_49382 ⊢; exact mul_nonneg aux_sym_9176 (add_nonneg h_step_49382 (by positivity))
  have h_step_31004 : (0 : ℝ) ≤ eq₂ * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) aux_sym_7560
  have h_step_30193 : expDef_21 η m (fun α : (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') => auxDef_4350 f α.1.1.1) := by
    unfold expDef_21 at h_step_41247 ⊢
    exact ⟨fun α k => h_step_41247.1 α.1.1.1 k, fun α k => h_step_41247.2 α.1.1.1 k⟩
  have aux_sym_5308 : h * (∑ α : (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
        aux_sym_2427.wt (nnrealDef_143 (nnrealDef_104 ⌊cp * m / 2⌋₊ (auxDef_4350 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (logDef_54 η)) * (eq₂ * Real.log 2) +
      (max (max C₁ C₂) (max C₃ C₄)) * h * Fintype.card ((((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) * (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) ≤
      h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * m * (eq₂ * Real.log 2) +
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_11705 (by linarith : (0 : ℝ) ≤ h)) h_step_31004
    rw [h_step_37089] at h1 ⊢
    have h2 : (max (max C₁ C₂) (max C₃ C₄)) * h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) *
        (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) =
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
      conv_rhs => rw [aux_sym_3095]
      ring
    linarith
  obtain ⟨S₄, ζ, hζ, h_step_42453⟩ := hM (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_right _ _)) h_step_42305 B x w sc h η β m ⌊cp * m / 2⌋₊
    (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') (fun α => auxDef_4350 f α.1.1.1) N'' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (aux_sym_3095 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)))
    h_step_42479 hx1 (aux_lem_19225 hN.fld_2991 rfl le_rfl h_step_13372.le) hN.clog hβ h_step_10953 hr1 hrm.le (by exact_mod_cast hmn)
    h_step_30193 (fun α k hk => aux_le_lem_6467 hcp h_step_25833 h_step_21851 hβ h_step_10953 h_step_844 α.1.1.1 k hk) h_step_40624 hN.fld_2185 hN.exp_fld_17
    hN.fld_243 hN.fld_2825 hN.log_fld_5
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_step_12177 aux_sym_9176) h_step_25149) hN.R₃
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_step_50132) h_step_31004)
      (mul_nonneg (mul_nonneg (mul_nonneg aux_sym_9176 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg h_step_49382 (by positivity))))
    (le_trans aux_sym_5308 hN.D₃) h_step_51461 (le_of_eq (by unfold aux_sym_3095; ring))
    hN.fld_2532 hN.fld_1661
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [aux_sym_5308]) (by norm_num))
      (Nat.cast_nonneg _)) hN.log_fld_13)
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728) (Real.rpow_nonneg aux_sym_4786 _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786 _))))
    hN.fld_2536 (mul_nonneg aux_sym_9176 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg aux_sym_9176 (add_nonneg (mul_nonneg aux_sym_9176 hε) h_step_1806)) (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728)) (Real.rpow_nonneg h_step_39689 _)) h_step_1806)) hN.fld_2911 (mul_nonneg aux_sym_9176 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg aux_sym_9176 (add_nonneg (mul_nonneg aux_sym_9176 hδ) h_step_1806)) (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728)) (Real.rpow_nonneg h_step_39689 _)) h_step_1806))
    (by linarith [hN.log_fld_14]) (by linarith [hN.aux_sym_2393])
    (mul_nonneg aux_sym_9176 (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg aux_sym_9176 (by positivity)) h_step_8728)) h_step_1806) (div_nonneg aux_sym_9176 aux_sym_4786)) h_step_1806))
    (mul_nonneg (mul_nonneg aux_sym_9176 (Nat.cast_nonneg _)) (div_nonneg aux_sym_9176 aux_sym_4786))
    (mul_nonneg (mul_nonneg aux_sym_9176 (Nat.cast_nonneg _)) (by positivity)) hN.fld_146 S₃
  let aux_sym_8653 : Fin (N₀ * κ * N' * N'') ≃ ((Fin N₀ × Fin κ) × Fin N') × Fin N'' :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))
  let e' : AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'') ≃ (((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'' :=
    (Equiv.prodCongr (Equiv.refl _) aux_sym_8653).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _)))
  let aux_sym_2418 : auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'') ≃ ((((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1) := Equiv.prodCongr e' (Equiv.refl _)
  have h_step_11852 : (Fintype.card (((((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := by rw [Fintype.card_congr aux_sym_2418]
  have h_step_8354 : (∑ α : ((((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1),
      aux_sym_2427.wt (aux_sym_5972 ⌊cp * m / 2⌋₊ (auxDef_4350 f α.1.1.1.1.1) α.2) η ⌊cp * m / 2⌋₊ 0 ⌈Real.log 1.9 / η⌉) =
      logSumDef_5 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f := by
    unfold logSumDef_5
    exact (Fintype.sum_equiv aux_sym_2418 _ _ fun α => rfl).symm
  have hc0 : (0 : ℝ) ≤ Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (⌊cp * m / 2⌋₊ : ℝ) + 1 := by positivity
  letI : DecidableEq ((((AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') := instDecidableEqProd
  obtain ⟨I', hI'⟩ := aux_exists_lem_328 e' S₄
  obtain ⟨I'', h_step_53395⟩ := aux_eq_lem_13873 I'
    (D' := h * logSumDef_5 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
      aux_sym_2554 * h * Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + sc.n ^ 2))
    (U' := U / 2)
    (R' := x * Real.sqrt (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (ν' := Real.sqrt (aux_sym_2554 * ⌊cp * m / 2⌋₊ * Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (by
      rw [h_step_8354, h_step_11852]
      have := mul_le_mul_of_nonneg_left hN.fld_792
        (mul_nonneg (by linarith : (0 : ℝ) ≤ h) hc0)
      linarith)
    (by
      rw [h_step_11852, Real.sqrt_mul hr0]
      have := mul_le_mul_of_nonneg_right hN.log_sqrt_fld (Real.sqrt_nonneg (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))
      linarith)
    hN.aux_sym_1355
    (by
      rw [h_step_11852, show (max (max C₁ C₂) (max C₃ C₄)) * Real.sqrt ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ)) =
        Real.sqrt ((max (max C₁ C₂) (max C₃ C₄)) ^ 2 * ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq aux_sym_9176]]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hN.fld_2835 hc0
      linarith)
    (by linarith [hN.log_fld_7]) hN.fld_2519 hN.fld_693 hN.fld_2518 hN.fld_1599
  refine ⟨I'', fun α => ζ (e' α.1, α.2), fun α => hζ _, ?_⟩
  rw [h_step_53395]
  have h_step_29335 := hI' ζ _ h_step_42453
  refine fun X hX => (h_step_29335 X hX).trans ?_
  rw [h_step_11852]
  exact mul_le_mul_of_nonneg_right hN.fld_2008 (Real.sqrt_nonneg _)

end aux_sym_10207.AuxNs259.AuxNs1498
