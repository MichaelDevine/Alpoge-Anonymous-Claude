module

public import Proofs.Topology.FilterLogNnrealLe8
public import Proofs.Topology.ZmodFilterLogLe2
public import Proofs.Topology.FilterExpLogLe8
public import Proofs.Topology.FilterLogNnrealLe11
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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem log_sqrt_le_lem_36 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R → ∀ β : ℝ, β ≤ 1 / 20 →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : AuxStruct302 w (aux_sym_5838.Box fun _ : AuxStruct196 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      AuxNs243 y R' D o → AuxNs462 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e₁) →
      ∃ I : AuxNs5245 (w := w) sc h η β m (Fin κ) q q₁ (fun α => auxDef_12788 η m α.2) (-(kl : ℤ))
          (D + sc.T ^ c) (R' + Θ ^ C) (o + sc.T ^ (-(49 / 50 : ℝ)))
          (Real.sqrt (Fintype.card (AuxStruct196 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + aux_decl_302 sc 9)
          (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + aux_decl_302 sc 2)
          ((e₁ + e + aux_decl_302 sc 9) / Real.sqrt (Fintype.card (AuxStruct196 κ m)))
          (sc.T ^ (1 / 1000 : ℝ)) 2 0,
        I.y = aux_decl_105 1 (fun _ => q) y := by
  obtain ⟨a₁, hA₁⟩ := AuxNs206.log_le_lem_345 hH
  obtain ⟨a₂, hA₂⟩ := AuxNs206.log_sqrt_le_lem_77 hH
  obtain ⟨a₃, h_step_6807⟩ := AuxNs206.log_le_lem_823 hH
  obtain ⟨a₄, h_step_25145⟩ := AuxNs206.log_le_lem_784 hH
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun ce hce => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA₁ ce (by omega)
  obtain ⟨C₂, c₂, h₂⟩ := hA₂ ce (by omega)
  obtain ⟨C₃, c₃, h₃⟩ := h_step_6807 ce (by omega)
  obtain ⟨C₄, c₄, h₄⟩ := h_step_25145 ce (by omega)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), max (max (max c₁ c₂) (max c₃ c₄)) 4000, ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS β hβ W q q₁ _ _ _ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ e₁ Λ e hR' hD0 h_step_39816
    ho h_step_55195 hδ he₁ he hΛ h_step_34305 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 aux_sym_10764
  have P₁ := h₁ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W q q₁ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_step_39816 ho h_step_55195 hδ he₁ he hΛ h_step_34305 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 aux_sym_10764
  have P₂ := h₂ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W q q₁ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_step_39816 ho h_step_55195 hδ he₁ he hΛ h_step_34305 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 aux_sym_10764
  have P₃ := h₃ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W q q₁ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_step_39816 ho h_step_55195 hδ he₁ he hΛ h_step_34305 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 aux_sym_10764
  have P₄ := h₄ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W q q₁ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_step_39816 ho h_step_55195 hδ he₁ he hΛ h_step_34305 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 aux_sym_10764
  have hκ : 0 < κ := by
    rw [hS.fld_690]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hS.ε_pos) 2)
  have hM : 0 < Real.sqrt (Fintype.card (AuxStruct196 κ m)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨((⟨0, hκ⟩ : Fin κ), (0 : Fin (m + 1)))⟩)
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_33088 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have h4 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc : Θ ^ (4000 : ℝ) ≤ sc.T := by
      have h' : Θ ^ (4000 : ℝ) ≤ Θ ^ ((max (max (max c₁ c₂) (max c₃ c₄)) 4000 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_step_36657 (by exact_mod_cast (le_max_right _ _))
      rw [Real.rpow_natCast] at h'
      exact le_trans h' hS.fld_2450
    calc Θ ^ 4 = (Θ ^ (4000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), show (4000 : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg h_step_23845 _) hc (by norm_num)
  have aux_sym_8200 : Real.log (∏ _α : AuxStruct196 κ m, (N : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have h_step_14765 : (κ : ℝ) ≤ Θ := hS.fld_1792
    have h_step_22233 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.fld_2815]
    have h3 : 0 ≤ Θ ^ 3 := pow_nonneg h_step_23845 3
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.aux_sym_9794 h_step_33088 (mul_nonneg h_step_23845 (by linarith))
          exact mul_le_mul h_step_14765 h_step_22233 (by positivity) h_step_23845
      _ ≤ Θ ^ 4 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show Θ ^ 4 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [hS.aux_sym_1209]) h3
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have h_step_43319 : AuxNs462 (aux_decl_105 1 (fun _ : AuxStruct196 κ m => q) y) (sc.T ^ (1 / 1000 : ℝ)) 2 0 := by
    have := of_zmod_log_lem_12 (q' := fun _ : AuxStruct196 κ m => q) 1 y aux_sym_8200
    rwa [NNReal.coe_one, mul_one] at this
  refine ⟨{
    fld_1735 := fun α j k => aux_le_lem_6179 hS.m_pos α.2 j k
    fld_497 := fun α j k => aux_le_lem_1429 hS.hη (-(kl : ℤ)) m α.2 j k
    fld_2099 := fun α j k hk => aux_eq_zero_lem_827 hk m α.2 j
    fld_1798 := fun α j k hk => aux_eq_lem_7735 (aux_lem_33029 hS.hη hS.aux_sym_600 hβ hk) m α.2 j
    y := aux_decl_105 1 (fun _ : AuxStruct196 κ m => q) y
    rat := P₁
    aux_sym_9458 := P₂
    abv := P₃
    upper := fun ζ₁ hG => by
      rw [div_mul_cancel₀ _ hM.ne']
      exact P₄ ζ₁ hG
    mod := h_step_43319
    fld_1934 := h_step_10218 }, rfl⟩

end aux_sym_10207.Base
