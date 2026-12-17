module

public import Proofs.Topology.FilterExpLog14
public import Proofs.Topology.FilterExpLogLe11
public import Proofs.Topology.FilterLogNnrealLe10
public import Proofs.Topology.FilterNnrealLe2
public import Proofs.Topology.FilterNnrealLe
public import Proofs.Topology.FilterLogNnreal4
public import Proofs.Topology.FilterNnreal7
public import Proofs.Topology.FilterExpLogLe4
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

namespace AuxNs6601

theorem eq_of_nnreal_lem_220 {w : AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {σ : Type}
    {F F' : σ → ℕ → ℝ → ℝ≥0} (hF : F = F') (ζ : ∀ α, ZmodDistLogStruct2 w sc q (F α)) (hζ : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) :
    ∃ ζ' : ∀ α, ZmodDistLogStruct2 w sc q (F' α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ' α)) ∧
      (fun α => (ζ' α).toAuxStruct302) = fun α => (ζ α).toAuxStruct302 := by
  subst hF
  exact ⟨ζ, hζ, rfl⟩

end AuxNs6601


theorem log_card_le_lem_25 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (q q' q₁ : ℕ) [NeZero q] [NeZero q'] [NeZero q₁] (aux_sym_491 : ℕ)
      (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) → 1 ≤ r →
    r ≤ m → (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → Nonempty G → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ q₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log q) * Real.log sc.T) *
      (2 / 5 * h) ≤ aux_sym_491 → (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : AuxStruct309 w sc h η (G × Fin κ) g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ ζ₁ : ∀ α : (G × Fin κ) × Fin (r + 1), ZmodDistLogStruct2 w sc q₁ ((logNnrealDef_4 r η ⌊Real.log ε₁ / η⌋ α.2).aux_sym_3831 h η),
      (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α)) →
      Le zmodDef_292 (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491)
        (AuxNs207.add (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302)))
        ((C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + aux_sym_7357.aux_decl_302 sc 9) *
          Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)))) := by
  obtain ⟨c₀, hTS⟩ := hT
  obtain ⟨C₁, hC₁, h_step_2299⟩ := AuxNs6601.log_le_lem_348
  refine ⟨max c₀ 20, fun ce hce => ?_⟩
  have h_step_9678 : c₀ ≤ ce := le_of_max_le_left hce
  have h_step_12304 : 20 ≤ ce := le_of_max_le_right hce
  obtain ⟨aux_sym_9327, aux_sym_9258, aux_sym_10075, h_step_21175⟩ := hTS ce h_step_9678
  obtain ⟨cG, h_step_21132⟩ := AuxNs6601.exp_log_le_lem_92 c₀ aux_sym_10075
  obtain ⟨h_step_18329, h_step_5837⟩ := AuxNs6601.log_nnreal_le_lem_5 aux_sym_9258 aux_sym_10075
  obtain ⟨aux_sym_2962, h_step_24712, cN, hN⟩ := AuxNs6601.aux_le_lem_5575 aux_sym_9258 aux_sym_10075
  obtain ⟨aux_sym_1549, aux_sym_9789, hE⟩ := AuxNs6601.aux_le_lem_10374 aux_sym_9327 aux_sym_9258 C₁
  obtain ⟨C, aux_sym_9197, h_step_43606, h_step_12645, hCE⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ aux_sym_2962 ≤ C ∧ aux_sym_1549 ≤ C :=
    ⟨max (max (max C₁ aux_sym_2962) aux_sym_1549) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  obtain ⟨aux_sym_2016, hI⟩ := h_step_2299 C h_step_43606 ce
  obtain ⟨c, aux_sym_4071, h_step_29595, h_step_7475, h_step_34580, h_step_51065⟩ : ∃ c : ℕ, cG ≤ c ∧ h_step_18329 ≤ c ∧ cN ≤ c ∧ aux_sym_9789 ≤ c ∧ aux_sym_2016 ≤ c :=
    ⟨cG + h_step_18329 + cN + aux_sym_9789 + aux_sym_2016, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, aux_sym_9197, c, ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ q q' q₁ _ _ _ aux_sym_491 D R o ε U δ hS hSt hr1 hrm hmn h_step_29959 h_step_25833 h_step_21851 h_step_42222 hε0
    aux_sym_3785 h_step_49939 hκ h_step_55426 h_step_7959 h_step_26375 h_step_49281 h_step_37030 h_step_32113 h_step_23884 hD0 hD1 hR1 h_step_6475 h_step_6791 aux_sym_6035 hU S ζ₁ hζ₁
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_7459 : 0 < h := lt_of_lt_of_le (pow_pos h_step_41466 c) hS.fld_2143
  have h_step_34664 : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card G * κ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_step_51548 : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨h_step_50137, aux_sym_8744, h_step_27380, h_step_18697, h_step_17464, h_step_5876, h_step_36235, h_step_35702, h_step_29810⟩ :=
    h_step_21132 c aux_sym_4071 ce h_step_9678 h_step_12304 B x Θ sc h η ε₁ _ hS hSt hε0 aux_sym_3785 h_step_49939
  obtain ⟨h_step_8765, h_step_14765, h_step_8142, h_step_34514, h_step_40367, h_step_36125, aux_sym_7601, ⟨R₀, h_step_27509, h_step_1575⟩, h_step_16153, h_step_13020, h_step_9480, hΛ, h_step_45788⟩ :=
    h_step_5837 c h_step_29595 Θ sc h η ε₁ r κ (Fintype.card G) _ hSt h_step_34664 hr1 h_step_51548 hε0 aux_sym_3785 h_step_49939 hκ hS.fld_2143
  have h_step_14938 : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  obtain ⟨N, hN1, h_step_23114, hN2, aux_sym_4271, aux_sym_9796, aux_sym_5204⟩ :=
    hN C h_step_12645 c h_step_7475 sc.T ε₁ κ r q₁ q' h_step_49552 hε0 aux_sym_3785 hr1 h_step_9480 h_step_14938 h_step_26375 h_step_49281
  haveI : NeZero N := ⟨by omega⟩
  haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
  have h_step_22689 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h5 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by
      have aux_sym_10106 := mul_le_mul h1 h4 zero_le_one (by positivity)
      have h7 := mul_le_mul aux_sym_10106 h2 zero_le_one (by positivity)
      simpa using h7
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h5 h3
      _ = q' * 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_55426
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith [hSt.ge]
  have h_step_33088 : Real.log N ≤ max Θ aux_sym_9258 := by
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log aux_sym_6804 (h_step_23114.trans h_step_22689)).trans (h_step_7959.trans (le_max_left _ _))
  set kl : ℕ := ⌈Real.log ε₁⁻¹ / η⌉₊ with aux_sym_8910
  set aux_sym_2565 : ℕ := ⌈Real.log 2 / η⌉₊ with h_step_22961
  have h_step_41469 : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨𝓔, -, hinj, aux_sym_2965, aux_sym_3246⟩ := h_step_21175 w sc aux_sym_8744 h_step_5876 h_step_36235 h_step_35702 h_step_29810 hS.aux_sym_3761 h_step_50137 ε₁ (max Θ aux_sym_9258) r κ hε0 aux_sym_3785
    (by rw [h_step_27380]; linarith) hκ hr1 (hrm.trans (by exact_mod_cast hmn)) h_step_8765 h_step_14765 h_step_8142 (hSt.aux_sym_4386.trans (le_max_left _ _)) h_step_40367 h_step_36125 aux_sym_7601
    (Real.toNNReal (2 / 5 * h)) kl kl aux_sym_2565 le_rfl (by rw [h_step_18697]) (by rw [h_step_41469, h_step_27380, h_step_17464]) (by rw [h_step_27380])
    (by rw [h_step_27380]) N hN2 h_step_33088
  obtain ⟨-, -, -, aux_sym_10764⟩ := aux_sym_3246 R₀ (by rw [h_step_41469]; exact h_step_27509) (by rw [h_step_41469]; exact h_step_1575)
  have hF : (fun α : (G × Fin κ) × Fin (r + 1) => (logNnrealDef_4 r η ⌊Real.log ε₁ / η⌋ α.2).aux_sym_3831 h η) =
      fun α => AuxNs77.nnrealFinsetIndicatorDef_8 aux_sym_8744 kl kl aux_sym_2565 (α.1.2, α.2) :=
    funext fun α => AuxNs6601.log_of_exp_lem aux_sym_8744 h η ε₁ r κ hr1 h_step_27380 hε0 aux_sym_3785 h_step_17464 α.1.2 α.2
  obtain ⟨ζ, h_step_35787, h_step_5183⟩ := AuxNs6601.eq_of_nnreal_lem_220 hF ζ₁ hζ₁
  have h_step_50534 : (1 : ℝ) ≤ √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  have h_step_51215 : (0 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_12805 : Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ h_step_45788
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_step_10738 : ∀ v : AuxNs829.AuxNs269, AuxNs207.AuxNs5581 (AuxStruct302.smul (Filter.aux_sym_4323 v)
      (aux_sym_86.aux_sym_201 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y)))
      ((aux_sym_491 : ℝ) / ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ)) (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    intro v
    rw [h_step_41469]
    exact hI c h_step_51065 Θ B x w sc h η m r (G × Fin κ) g q q' aux_sym_491 D R o ε U δ hS hSt hr1 hrm hmn h_step_29959 h_step_55426 h_step_7959 h_step_32113
      h_step_23884 hD0 hD1 hR1 ⟨⟨Classical.arbitrary G, ⟨0, by omega⟩⟩⟩ h_step_6475 h_step_6791 aux_sym_6035 hU S v
  have hle : ∀ v : AuxNs829.AuxNs269, Le (AuxNs77.zmodFinsetDef_19 (G := G) 𝓔 N)
      (aux_sym_86.aux_sym_201 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y))
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux ((0 : ℕ) : ℝ≥0) id (Filter.auxDef_66 (w := w) r v (Filter.finsetDef_400 𝓔 N)))
      (aux_sym_7357.aux_decl_302 sc 5 * √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) := fun v =>
    AuxNs207.aux_lem_29511 (by
      have hl := AuxNs77.FilterLogNs2.nnreal_of_log_finset_lem h_step_50137 v 𝓔 N _ Θ hinj aux_sym_2965 aux_sym_4271 h_step_22689 h_step_7959 hSt.ge 0
        (by simpa using h_step_23845) (by simpa using h_step_16153) h_step_45788 (nnrealDef_57 r S.st.y)
      simpa only [Nat.cast_zero] using hl) (le_mul_of_one_le_right h_step_51215 h_step_50534)
  have hx := aux_sym_10764 G (fun _ => q') (fun v => aux_sym_86.aux_sym_201 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0
      (nnrealDef_57 r S.st.y)) (fun _ => 0) (aux_sym_7357.aux_decl_302 sc 5) (Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ))) _ 0
    h_step_13020 h_step_12805 hΛ (fun _ => by simp only [Nat.cast_zero]; exact le_max_of_le_left h_step_23845) (fun _ => aux_sym_4271)
    (fun v => aux_sym_86.of_zmod_log_lem_3 (q' := fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 _ le_rfl) aux_sym_491
    (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) h_step_10738 hle q₁ aux_sym_9796 aux_sym_5204 ζ h_step_35787
  have h2 := AuxNs207.aux_lem_6993 hx ((10 * r : ℝ≥0)⁻¹)
  have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ha : (10 * r : ℝ≥0)⁻¹ * (5 * r + AuxNs77.sum_aux_3 fun _ : AuxNs829.AuxNs269 => ((0 : ℕ) : ℝ≥0)) = 1 / 2 := by
    simp only [AuxNs77.sum_aux_3, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hb : (10 * r : ℝ≥0)⁻¹ * (5 * r) = 1 / 2 := by
    field_simp
    ring
  have h3 := AuxNs207.aux_lem_32163 h2 (AuxNs6601.of_nnreal_lem_277 _ _ _ _ _ ha hb _)
  rw [h_step_5183] at h3
  refine AuxNs207.aux_lem_29511 h3 ?_
  have ha0 : (0 : ℝ) ≤ (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have aux_sym_4153 : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
    rw [NNReal.coe_inv]
    push_cast
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  exact hE C hCE c h_step_34580 sc Θ r ε₁ o _ _ hSt.ge hSt.pow_le hr1 hε0 h_step_6475 (Nat.cast_nonneg _) ha0 aux_sym_4153

end aux_sym_10207.AuxNs259
