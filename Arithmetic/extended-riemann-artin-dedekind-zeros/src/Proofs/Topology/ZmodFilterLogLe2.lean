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
public import Proofs.Topology.FilterExpLog15
public import Proofs.Topology.FilterExpLogLe19
public import Proofs.Topology.FilterSqrtNnrealLe3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem aux_le_lem_5388 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem log_sqrt_le_lem_77 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      aux_sym_1607 (aux_decl_105 1 (fun _ : AuxStruct196 κ m => q) y) ≤
        Real.sqrt (Fintype.card (AuxStruct196 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + aux_decl_302 sc 9 := by
  obtain ⟨h_step_15061, hC⟩ := FilterExpNs7.aux_le_lem_10524 hH
  refine ⟨h_step_15061, fun ce hce => ?_⟩
  obtain ⟨c₀, hC⟩ := hC ce hce
  refine ⟨0, max c₀ 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS W q q₁ _ _ _ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ e₁ Λ e h_step_28969 hD0 hD1 h_step_6475
    h_step_55195 hδ he₁ he h_step_24673 h_step_25591 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 hcell
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have aux_sym_2708 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_44329 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) hqW
  have h_step_23626 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h_step_31419
  have h_step_4122 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h_step_10218
  have h_step_5399 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (h_step_4122.trans h_step_44329)
  have h_step_7468 : W ≤ N := by exact_mod_cast h_step_23626
  obtain ⟨ζ, hζ⟩ := hC C c hc0 B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W h_step_5399 h_step_7468
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have aux_sym_5406 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 hc3) hS.fld_2450
  have h_step_3251 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact aux_sym_5406
  have hε0 : 0 < ε := hS.ε_pos
  have h_step_21194 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hε0]; exact le_trans hS.aux_sym_4997 (by norm_num))
  have h_step_39972 : Real.log ε⁻¹ ≤ Θ :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)) (by linarith)) hS.fld_2933
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_step_22233 : (m : ℝ) ≤ Θ := hS.fld_2815
  have h_step_14765 : (κ : ℝ) ≤ Θ := hS.fld_1792
  have h_step_28070 : 0 < κ := by
    rw [hS.fld_690]; exact Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
    simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have aux_sym_7333 : (0 : ℝ) < Fintype.card (AuxStruct196 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast h_step_28070
    positivity
  have hσ : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ h_step_3251
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 2) :=
      mul_le_mul h_step_14765 (by linarith) (by positivity) (by linarith)
    exact h1.trans (aux_le_lem_5388 h_step_16016)
  set aux_sym_2733 : ℝ := Real.sqrt (m * (Real.log ε⁻¹ + 2)) with h_step_44550
  have h_step_8608 : 0 ≤ (m : ℝ) * (Real.log ε⁻¹ + 2) := by positivity
  have h_step_12593 : aux_sym_2733 ^ 2 = m * (Real.log ε⁻¹ + 2) := Real.sq_sqrt h_step_8608
  have h_step_43695 : 1 ≤ aux_sym_2733 := by
    rw [h_step_44550, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
      (mul_le_mul hm1 (by linarith) (by norm_num) (by linarith)))
  have h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ h_step_3251
    have h1 : aux_sym_2733 ≤ aux_sym_2733 ^ 2 := le_self_pow₀ h_step_43695 (by norm_num)
    have h2 : (m : ℝ) * (Real.log ε⁻¹ + 2) ≤ Θ * (Θ + 2) :=
      mul_le_mul h_step_22233 (by linarith) (by positivity) (by linarith)
    rw [h_step_12593] at h1
    exact h1.trans (h2.trans (aux_le_lem_5388 h_step_16016))
  have h_step_8739 := fun α : AuxStruct196 κ m => (FilterExpNs3.log_le_lem_593 hS.hh hS.hη hS.aux_sym_600 hε0 hS.aux_sym_4997 hS.m_pos hS.log_fld_28 hS.aux_sym_9750
    α.2).2.2.2 sc.n hS.aux_sym_2600
  have h_step_33319 : ∀ α : AuxStruct196 κ m, integralNnrealFinsetDef sc.n ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η)
      ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η) ≤ aux_sym_2733 ^ 2 := fun α => h_step_12593 ▸ h_step_8739 α
  have hsq : Real.sqrt (Fintype.card (AuxStruct196 κ m)) ≠ 0 := (Real.sqrt_pos.mpr aux_sym_7333).ne'
  have hle : Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
      (e₁ / Real.sqrt (Fintype.card (AuxStruct196 κ m)) * Real.sqrt (Fintype.card (AuxStruct196 κ m))) := by
    rw [div_mul_cancel₀ _ hsq]
    exact hcell ζ hζ
  have h_step_48820 : ∀ X : aux_sym_1797 → ∀ α : AuxStruct196 κ m, ZMod ((fun _ : AuxStruct196 κ m => N) α), AuxNs2909 X →
      aux_sym_2804 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← aux_eq_lem_14495 y X hX]
    exact (AuxNs5984.aux_le_lem_6835 h_step_28969 h_step_6475 aux_sym_8683).trans h_step_55195
  have h_step_1806 := FilterSqrtNs4.aux_le_lem_8787 hS.aux_sym_4140 aux_sym_7333.le hσ h_step_24673 h_step_25591
  have hsum : ∑ α : AuxStruct196 κ m, integralNnrealFinsetDef sc.n ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η)
      ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η) ≤ Fintype.card (AuxStruct196 κ m) * (m * (Real.log ε⁻¹ + 2)) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun α : AuxStruct196 κ m => integralNnrealFinsetDef sc.n
      ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η) ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η)) (m * (Real.log ε⁻¹ + 2))
      (fun α _ => h_step_8739 α)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have h_step_54948 := Real.sqrt_le_sqrt hsum
  have h_step_37809 : 0 ≤ aux_decl_302 sc 9 := Real.rpow_nonneg aux_sym_4786.le _
  unfold aux_sym_1607
  split_ifs with hX
  · have hb := AuxNs1747.card_sum_le_of_zmod_lem_7 (w := w) (sc := sc) hS.aux_sym_4140 hσ h_step_43695 h_step_38455 (q := fun _ : AuxStruct196 κ m => N)
      (D := fun _ : AuxStruct196 κ m => W) (q' := fun _ : AuxStruct196 κ m => q)
      (p' := fun α : AuxStruct196 κ m => (auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η) h_step_33319
      (fun _ => le_trans (mul_le_mul_of_nonneg_left aux_sym_2708 (Nat.cast_nonneg _)) hqW)
      (fun _ => le_trans (mul_le_mul_of_nonneg_left aux_sym_2708 (Nat.cast_nonneg _)) h_step_31419) y h_step_48820 hζ hle aux_sym_3024
      hX.choose_spec
    refine hb.trans ?_
    have aux_sym_4200 : (e₁ / Real.sqrt (Fintype.card (AuxStruct196 κ m)) + auxDef_10536 sc / 2) * Real.sqrt (Fintype.card (AuxStruct196 κ m)) =
        e₁ + auxDef_10536 sc / 2 * Real.sqrt (Fintype.card (AuxStruct196 κ m)) := by
      rw [add_mul, div_mul_cancel₀ _ hsq]
    rw [aux_sym_4200]
    linarith
  · have := Real.sqrt_nonneg (Fintype.card (AuxStruct196 κ m) * (m * (Real.log ε⁻¹ + 2)))
    linarith

end aux_sym_10207.Base.AuxNs206
