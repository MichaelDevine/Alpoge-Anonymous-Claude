module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Metric.ZmodDistLog8
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Topology.FilterLogSqrtLe10
public import Proofs.Topology.FilterLogSqrtLe2
public import Proofs.Topology.FilterExpLogLe12
public import Proofs.Topology.ZmodFilterLog4
public import Proofs.Topology.FilterLogSqrtLe6
public import Proofs.General.Nnreal32
public import Proofs.Topology.FilterExpLogIff
public import Proofs.General.ExpLogNnreal3
public import Proofs.ZMod.ZmodLogNnreal
public import Proofs.General.LogLe67
public import Proofs.Topology.ZmodFilterLogLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs4700

open aux_sym_10207.Base aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs259

open Classical

theorem of_zmod_nnreal_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {ι : Type} {a b : ι → ℕ → ℝ → ℝ≥0}
    (e : a = b) {P : (ι → AuxStruct302 w (ZMod q)) → Prop}
    (h : ∀ ζ : ∀ i, ZmodDistLogStruct2 w sc q (a i), (∀ i, aux_sym_7357.ZmodNnrealStruct (ζ i)) → P fun i => (ζ i).toAuxStruct302) :
    ∀ ζ : ∀ i, ZmodDistLogStruct2 w sc q (b i), (∀ i, aux_sym_7357.ZmodNnrealStruct (ζ i)) → P fun i => (ζ i).toAuxStruct302 := by
  subst e; exact h

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_23 (hH : aux_sym_9833.expNnrealDef_4) (hT : AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∃ C₁ K c : ℕ,
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ U β : ℝ) (n κ kl aux_sym_2565 aux_sym_7106 R W q q₁ : ℕ) [NeZero q] [NeZero q₁],
      AuxNs3334 ce C₁ c B x sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R → 0 ≤ x → 0 < β → β ≤ 1 / 20 → η ≤ 1 / 10000 →
      (R : ℝ) ≤ nnrealDef_219 h * Θ ^ (C₁ + 1) →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ aux_sym_7106 →
      (aux_sym_7106 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (AuxNs5245 w sc h η β n (Fin κ) q q₁ (fun α => auxDef_12788 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-A))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0) := by
  have aux_sym_4786 := hT
  obtain ⟨c₀, h_step_21175⟩ := aux_sym_4786
  obtain ⟨aux_sym_8600, aux_sym_4628⟩ := aux_decl_136 hH
  obtain ⟨el, aux_sym_4292⟩ := aux_decl_171 hH hT
  obtain ⟨ev, aux_sym_774⟩ := nnreal_card_le_lem_3 hH
  obtain ⟨em, aux_sym_10576⟩ := aux_decl_243 hH
  obtain ⟨aux_sym_5656, aux_sym_9512⟩ := log_sqrt_le_lem_36 hH
  refine ⟨c₀ + aux_sym_8600 + el + ev + em + aux_sym_5656, fun ce hce => ?_⟩
  obtain ⟨_, aux_sym_9258, aux_sym_10075, aux_sym_6091⟩ := h_step_21175 ce (by omega)
  obtain ⟨AuxStruct76, aux_sym_4628⟩ := aux_sym_4628 ce (by omega) aux_sym_9258 aux_sym_10075
  obtain ⟨aux_sym_8690, aux_sym_3836, aux_sym_774⟩ := aux_sym_774 ce (by omega) aux_sym_9258 aux_sym_10075
  obtain ⟨aux_sym_1951, cm, aux_sym_10576⟩ := aux_sym_10576 ce (by omega)
  obtain ⟨aux_sym_2857, cr, aux_sym_9512⟩ := aux_sym_9512 ce (by omega)
  obtain ⟨aux_sym_4159, h_step_29593⟩ : ∃ aux_sym_4159 : ℝ, aux_sym_4159 = 2 * ((AuxStruct76 : ℝ) + 1) ^ 2 + 10 * ((aux_sym_9258 : ℝ) + 1) + 100 := ⟨_, rfl⟩
  refine ⟨aux_sym_4159, by rw [h_step_29593]; positivity, fun A => ?_⟩
  obtain ⟨aux_sym_995, cl, aux_sym_4292⟩ := aux_sym_4292 ce (by omega) aux_sym_9258 aux_sym_10075 (A + 2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = aux_sym_9258 + AuxStruct76 + aux_sym_8690 + aux_sym_1951 + aux_sym_2857 + aux_sym_995 + 16 := ⟨_, rfl⟩
  obtain ⟨ch, aux_sym_4628⟩ := aux_sym_4628 (C₁ + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C₁ + 1 + AuxStruct76 + aux_sym_8690 + aux_sym_1951 + aux_sym_2857 + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 20000 * (K + ⌈A⌉₊ + 10) + c₀ + aux_sym_10075 + aux_sym_3836 + cm + cr + cl + ch := ⟨_, rfl⟩
  refine ⟨C₁, K, c, ?_⟩
  intro B x w sc h η ε Θ U β n κ kl aux_sym_2565 aux_sym_7106 R W q q₁ _ _ hS hx hβ hβ' hη hR hq₁ h_step_55426 hqW h_step_31419 h_step_21492 hU₁ hU₂
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have hn1 : 1 ≤ n := hS.m_pos
  have h_step_14462 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have aux_sym_3785 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hS.ε_pos).mpr (by linarith [hS.aux_sym_4997])
  have h_step_9480 : (1 : ℝ) ≤ κ := by
    rw [hS.fld_690]; exact (one_le_pow₀ aux_sym_3785).trans (Nat.le_ceil _)
  have h_step_4700 : (1 : ℝ) ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le h_step_9480 h_step_14462
  have h_step_13241 : sc.T ^ c ≤ h := hS.aux_sym_4392.fld_2143
  have h_step_39800 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_23650 : (1 : ℝ) ≤ h := h_step_39800.trans h_step_13241
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have aux_sym_6200 : (1 : ℝ) ≤ W := (one_le_mul_of_one_le_of_one_le aux_sym_1386 h_step_53901).trans hqW
  have h_step_37859 : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have h_step_33495 : ∀ (a y : ℝ) (C' c' : ℕ), 1 ≤ a → 1 ≤ y → C' ≤ C₁ → c' ≤ c →
      a * (C' : ℝ) ^ n * ((κ : ℝ) * n) ^ C' * y ^ c' ≤ a * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * y ^ c := by
    intro a y C' c' ha hy hC hc'
    have ha0 : 0 ≤ a := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1 : (C' : ℝ) ^ n ≤ (C₁ : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) n
    have h2 : ((κ : ℝ) * n) ^ C' ≤ ((κ : ℝ) * n) ^ C₁ := pow_le_pow_right₀ h_step_4700 hC
    have h3 : y ^ c' ≤ y ^ c := pow_le_pow_right₀ hy hc'
    apply mul_le_mul _ h3 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg ha0 (by positivity)) (by positivity))
    apply mul_le_mul _ h2 (by positivity) (mul_nonneg ha0 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 ha0
  have h_step_49425 : (1 : ℝ) ≤ aux_sym_7106 := le_trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le aux_sym_6200 (one_le_pow₀ h_step_37859)) (one_le_pow₀ h_step_4700)) h_step_39800) h_step_31419
  have : NeZero W := ⟨by exact_mod_cast (show (W : ℝ) ≠ 0 by linarith)⟩
  have : NeZero aux_sym_7106 := ⟨by exact_mod_cast (show (aux_sym_7106 : ℝ) ≠ 0 by linarith)⟩
  have aux_sym_5102 : ∀ k p : ℕ, 0 < k → k * p ≤ c → Θ ^ p ≤ sc.T ^ ((k : ℝ)⁻¹) :=
    fun k p hk hp => LogNs7.aux_le_lem_5235 h_step_36657 hS.fld_2450 hk hp
  have h_step_47979 : ∀ p : ℕ, 1000 * p ≤ c → Θ ^ p ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro p hp
    have := aux_sym_5102 1000 p (by norm_num) hp
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have h_step_51316 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_34464 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_26197 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have aux_sym_5417 : 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 := LogNs7.log_le_lem_65 h_step_41466
    ((pow_le_pow_left₀ (by norm_num) hS.aux_sym_1209 10).trans (aux_sym_5102 2000 10 (by norm_num) (by omega)))
  have h_step_45179 : ∀ i, 0 ≤ aux_sym_7357.aux_decl_302 sc i := fun i => by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg h_step_41466.le _
  have h_step_9016 : ∀ i j : ℕ, i ≤ j → aux_sym_7357.aux_decl_302 sc i ≤ aux_sym_7357.aux_decl_302 sc j := by
    intro i j hij
    unfold aux_sym_7357.aux_decl_302
    apply Real.rpow_le_rpow_of_exponent_le aux_sym_9572
    have : ((1 : ℝ) / 3) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    linarith
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_37809 : aux_sym_7357.aux_decl_302 sc 9 ≤ Θ ^ (-A) / 100 := by
    unfold aux_sym_7357.aux_decl_302; exact LogNs7.aux_le_lem_3778 h_step_41466 hS.aux_sym_1209 (aux_sym_5102 19683 _ (by norm_num) (by omega))
  have hS0 := hS.mono hx (show 0 ≤ C₁ by omega) (show c₀ ≤ c by omega)
  have hST := hS.mono hx (show aux_sym_9258 ≤ C₁ by omega) (show aux_sym_10075 ≤ c by omega)
  have h_step_54327 := hS.mono hx (show AuxStruct76 ≤ C₁ by omega) (show ch ≤ c by omega)
  have h_step_16026 := hS.mono hx (show aux_sym_995 ≤ C₁ by omega) (show cl ≤ c by omega)
  have h_step_54617 := hS.mono hx (show aux_sym_8690 ≤ C₁ by omega) (show aux_sym_3836 ≤ c by omega)
  have h_step_50624 := hS.mono hx (show aux_sym_1951 ≤ C₁ by omega) (show cm ≤ c by omega)
  have h_step_34500 := hS.mono hx (show aux_sym_2857 ≤ C₁ by omega) (show cr ≤ c by omega)
  have h_step_5876 : AuxNs1240 c₀ sc hS.aux_sym_7090 := by
    refine ⟨⟨?_, hS.fld_1356⟩, hS0.wide⟩
    rw [hS.aux_sym_4392.aux_sym_3761]
    exact inv_anti₀ (pow_pos h_step_41466 _) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  have hϖ : ((nnrealDef_219 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
    unfold nnrealDef_219; exact Real.coe_toNNReal _ (by linarith)
  have hRT : (R : ℝ) ≤ nnrealDef_219 h * sc.T := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans hS.fld_2450
  obtain ⟨𝓔, aux_sym_8036, hinj, aux_sym_7917, h_step_21899⟩ := aux_sym_6091 w sc hS.aux_sym_7090 h_step_5876 hST.wide hST.aux_sym_8111 hST.aux_sym_4392.fld_1383 hS.aux_sym_4392.aux_sym_3761 hS.aux_sym_4140
    ε Θ n κ hS.ε_pos hS.aux_sym_4997 (by show η ≤ 1 / 10; linarith [hS.aux_sym_600]) hS.fld_690 hn1 hS.aux_sym_2600 hS.fld_2815 hS.fld_1792 hS.fld_2933
    hS.log_fld_32 hS.aux_sym_1209 hST.fld_1783 hST.fld_2450 (nnrealDef_219 h) kl kl aux_sym_2565 le_rfl (le_of_eq rfl)
    (by
      rw [hϖ]; simp only [AuxNs3334.aux_sym_7090, expDef_50]
      rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    hS.log_fld_28 hS.aux_sym_9750 aux_sym_7106 hST.aux_sym_3267 hS.aux_sym_9794
  obtain ⟨-, h_step_46653, h_step_13369, -⟩ := h_step_21899 R hST.fld_1518 hRT
  have h_step_32471 := aux_sym_4628 B x w sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R h_step_54327 𝓔 ⟨aux_sym_8036, hinj, aux_sym_7917⟩ hR
  have h_step_36125 : ∀ C' : ℕ, C' ≤ C₁ → (C' : ℝ) ≤ Θ := fun C' h' => le_trans (by exact_mod_cast h') hS.fld_1783
  have h_step_4250 : (n : ℝ) ≤ Θ := hS.fld_2815
  have h_step_14765 : (κ : ℝ) ≤ Θ := hS.fld_1792
  have h_step_33088 : Real.log (aux_sym_7106 : ℝ) ≤ Θ := hS.aux_sym_9794
  have h_step_19308 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_step_4700
  have h_step_13874 : 0 ≤ Real.log (aux_sym_7106 : ℝ) := Real.log_nonneg h_step_49425
  have h_step_4288 : (nnrealDef_219 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have h_step_35439 : (AuxStruct76 : ℝ) ≤ Θ := h_step_36125 AuxStruct76 (by omega)
  obtain ⟨h_step_54353, hX⟩ := LogNs7.log_le_lem_419 (AuxStruct76 := AuxStruct76) hS.aux_sym_1209 h_step_35439 h_step_4250 h_step_14765 h_step_4700 h_step_49425 h_step_33088 (by positivity) h_step_4288
    ((pow_le_pow_right₀ h_step_36657 (by omega)).trans hS.fld_2450)
  have h_step_20341 : 0 ≤ (AuxStruct76 : ℝ) * nnrealDef_219 h * n ^ 2 * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n))) + sc.T ^ ch :=
    add_nonneg h_step_54353 (pow_nonneg h_step_41466.le _)
  have h_step_37054 : (5 * (n : ℝ))⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_step_10054 : (0 : ℝ) ≤ (5 * (n : ℝ))⁻¹ := by positivity
  have h_step_38058 := mul_le_mul_of_nonneg_right h_step_37054 h_step_20341
  have h_step_14063 := mul_nonneg h_step_10054 h_step_20341
  have hTs : ∀ c' : ℕ, c' + 1 ≤ c → sc.T ^ c' * 100 ≤ h := by
    intro c' hc'
    have h1 : sc.T ^ (c' + 1) ≤ h := (pow_le_pow_right₀ aux_sym_9572 hc').trans h_step_13241
    rw [pow_succ] at h1
    have := mul_le_mul_of_nonneg_left sc.aux_sym_5686 (pow_nonneg h_step_41466.le c')
    linarith
  have h_step_36435 : 100 * h ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_left sc.aux_sym_5686 (show (0 : ℝ) ≤ h by linarith)
    linarith
  have h_step_50349 : ∀ a : ℕ, a + 1 ≤ K → Θ ^ a * 100 ≤ Θ ^ K := by
    intro a ha
    calc Θ ^ a * 100 ≤ Θ ^ a * Θ := mul_le_mul_of_nonneg_left hS.aux_sym_1209 (pow_nonneg h_step_23845.le _)
      _ = Θ ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ Θ ^ K := pow_le_pow_right₀ h_step_36657 ha
  have h_step_43633 : Θ ^ K ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_47979 K (by omega)
  have h_step_16861 : 100 ≤ Θ ^ K := by have := h_step_50349 0 (by omega); rw [pow_zero, one_mul] at this; exact this
  have aux_sym_9449 : (0 : ℝ) ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg h_step_41466.le _
  have aux_sym_799 : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_47979 2 (by omega)
  have h_step_7507 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_47979 3 (by omega)
  have h_step_48448 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hS.aux_sym_1209]
  have h_step_10355 : 5 * (100 * (n : ℝ) + 2) + 100 ≤ Θ ^ 3 := by
    have : Θ * 10000 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_left h_step_48448 h_step_23845.le
      have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
      linarith
    linarith
  have h_step_23601 : 0 ≤ (aux_sym_9258 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) := by positivity
  have h_step_49655 := h_step_9016 7 9 (by norm_num)
  have aux_sym_2947 := h_step_9016 2 9 (by norm_num)
  have h_step_32593 := h_step_45179 7
  have h_step_37501 := h_step_45179 9
  have aux_sym_6035 : (0 : ℝ) ≤ Θ ^ (-(A + 2)) := Real.rpow_nonneg h_step_23845.le _
  have h_step_28969 : (0 : ℝ) ≤ Θ ^ (C₁ + 1 + AuxStruct76) := pow_nonneg h_step_23845.le _
  have aux_sym_10642 : (0 : ℝ) ≤ Θ ^ aux_sym_8690 := pow_nonneg h_step_23845.le _
  have hm0 : (0 : ℝ) ≤ Θ ^ aux_sym_1951 := pow_nonneg h_step_23845.le _
  have hr0 : (0 : ℝ) ≤ Θ ^ aux_sym_2857 := pow_nonneg h_step_23845.le _
  have h_step_14058 : (0 : ℝ) ≤ sc.T ^ aux_sym_3836 := pow_nonneg h_step_41466.le _
  have h_step_42773 : (0 : ℝ) ≤ sc.T ^ cm := pow_nonneg h_step_41466.le _
  have h_step_55274 : (0 : ℝ) ≤ sc.T ^ cr := pow_nonneg h_step_41466.le _
  have h_step_52567 := hTs aux_sym_3836 (by omega)
  have hTm := hTs cm (by omega)
  have h_step_19766 := hTs cr (by omega)
  have h_step_6216 := hTs ch (by omega)
  have h_step_5018 : (0 : ℝ) ≤ aux_sym_8690 * Θ ^ (-(A + 2)) := mul_nonneg (Nat.cast_nonneg _) aux_sym_6035
  have h_step_37551 := h_step_50349 (C₁ + 1 + AuxStruct76) (by omega)
  have h_step_45529 := h_step_50349 aux_sym_8690 (by omega)
  have h_step_51115 := h_step_50349 aux_sym_1951 (by omega)
  have h_step_33797 := h_step_50349 aux_sym_2857 (by omega)
  have h_step_11559 : Real.log 𝓔.card + (Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * Real.log aux_sym_7106
      ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine (ZmodFilterNs3.log_card_le_of_finset_lem_6 𝓔 aux_sym_8036 hinj (by positivity) aux_sym_7917).trans ?_
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h_step_1738 : ((aux_sym_9258 + 1 : ℕ) : ℝ) ≤ Θ := h_step_36125 (aux_sym_9258 + 1) (by omega)
    push_cast at h_step_1738
    exact LogNs7.log_le_lem_613 hS.aux_sym_1209 h_step_1738 h_step_4250 h_step_14765 h_step_14462 h_step_9480 h_step_49425 h_step_33088 (h_step_47979 6 (by omega))
  obtain ⟨h_step_41547, aux_sym_7533, aux_sym_2159, aux_sym_6600⟩ := aux_sym_774 B x w sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R h_step_54617 𝓔 ⟨aux_sym_8036, hinj, aux_sym_7917⟩
    (U + 30 * Real.log sc.T) (Θ ^ (-(A + 2))) _ (sc.T ^ (1 / 1000 : ℝ)) _ _ _ _ _
    (le_trans (h_step_33495 _ _ _ _ h_step_49425 h_step_17128 (by omega) (by omega)) h_step_21492)
    (by linarith [h_step_51316]) (by linarith) le_rfl h_step_11559 (by positivity) (by linarith)
    h_step_20341 (by linarith) (one_le_pow₀ h_step_36657) (by linarith) aux_sym_6035 (by linarith) h_step_32593 aux_sym_9449
    (by
      intro Q _ hQ h_step_8187 h_step_21208 h_step_48140 J
      obtain ⟨k, rfl⟩ := hQ
      have aux_sym_969 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      refine aux_sym_4292 B x w sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R h_step_16026 𝓔 ⟨aux_sym_8036, hinj, aux_sym_7917⟩ k ?_ (by rw [← aux_sym_969]; exact h_step_21208)
        (by rw [← aux_sym_969]; linarith) J
      have h3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ (2 : ℝ) ^ k := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.log_pow]
        exact Real.exp_le_exp.mpr (by rw [← aux_sym_969]; exact h_step_21208)
      exact le_trans (le_trans (h_step_33495 _ _ _ _ h_step_49425 h_step_17128 (by omega) (by omega)) h_step_21492) h3)
    h_step_13369 (aux_lem_11021 h_step_46653 (by positivity) (h_step_47979 aux_sym_9258 (by omega))) h_step_32471
  have h_step_3530 : (q₁ : ℝ) ≤ W := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q₁ by positivity) h_step_53901
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q by positivity) h_step_53901
    linarith
  have h_step_11232 : ∀ (a : ℝ) (c' : ℕ), 0 ≤ a → a ≤ C₁ → c' ≤ c → (a / ε) ^ n * sc.T ^ c' ≤ q₁ := by
    intro a c' ha aux_sym_10452 hc'
    refine le_trans ?_ hq₁
    apply mul_le_mul _ (pow_le_pow_right₀ aux_sym_9572 hc') (pow_nonneg h_step_41466.le _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hS.ε_pos.le) _)
    exact pow_le_pow_left₀ (div_nonneg ha hS.ε_pos.le) (div_le_div_of_nonneg_right aux_sym_10452 hS.ε_pos.le) n
  have h_step_23626 : (W : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258 * sc.T ^ aux_sym_10075 ≤ aux_sym_7106 :=
    le_trans (h_step_33495 _ _ _ _ aux_sym_6200 aux_sym_9572 (by omega) (by omega)) h_step_31419
  have h_step_41414 : ((aux_sym_9258 : ℝ) / ε) ^ n * sc.T ^ aux_sym_10075 ≤ W :=
    (h_step_11232 _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show aux_sym_9258 ≤ C₁ by omega)) (by omega)).trans h_step_3530
  have h_step_40316 := of_zmod_nnreal_lem_4 (q := W) (funext fun α => aux_eq_lem_8100 h_step_54617.hh h_step_54617.hη h_step_54617.aux_sym_600 kl aux_sym_2565 α)
    (P := fun f => Le zmodDef_292 (zmodNnrealFinsetDef_7 (w := w) 𝓔 aux_sym_7106 (nnrealDef_219 h) R) (AuxStruct302.aux_decl_151 f)
      ((aux_sym_9258 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) + aux_sym_7357.aux_decl_302 sc 7 + aux_sym_7357.aux_decl_302 sc 9))
    (aux_sym_7533 W h_step_23626 h_step_41414)
  have h_step_5628 : (W : ℝ) * sc.T ^ 10 ≤ aux_sym_7106 := by
    refine le_trans ?_ h_step_31419
    have a1 : (1 : ℝ) ≤ (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_37859) (one_le_pow₀ h_step_4700)
    have a3 : sc.T ^ 10 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc (W : ℝ) * sc.T ^ 10 ≤ (W * ((C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁)) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (by linarith) a1) a3 (by positivity) (by positivity)
      _ = _ := by ring
  have h_step_17156 : (16 : ℝ) ≤ C₁ := by exact_mod_cast (show 16 ≤ C₁ by omega)
  obtain ⟨aux_sym_4212, aux_sym_10110, h_step_46491, aux_sym_3485⟩ := aux_sym_10576 B x w sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R h_step_50624 W
    h_step_5628 ((h_step_11232 16 cm (by norm_num) h_step_17156 (by omega)).trans h_step_3530) (zmodNnrealFinsetDef_7 (w := w) 𝓔 aux_sym_7106 (nnrealDef_219 h) R) _ _ _ _ _ _ _ _ _
    (by linarith [one_le_pow₀ (n := C₁ + 1 + AuxStruct76) h_step_36657]) (by linarith)
    (add_nonneg (mul_nonneg h_step_10054 h_step_20341) h_step_14058) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) (by linarith) le_rfl (by linarith) (by linarith) aux_sym_6600 aux_sym_2159 h_step_41547 h_step_40316
  obtain ⟨I, -⟩ := aux_sym_9512 B x w sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R h_step_34500 β hβ' W q q₁ h_step_5628 hqW h_step_55426
    (h_step_11232 16 cr (by norm_num) h_step_17156 (by omega))
    (zmodDef_224 W (zmodNnrealFinsetDef_7 (w := w) 𝓔 aux_sym_7106 (nnrealDef_219 h) R)) _ _ _ _ _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) aux_sym_4212 aux_sym_10110 h_step_46491 aux_sym_3485
  have hk₀ : (⌊Real.log ε / η⌋ : ℤ) = -(kl : ℤ) := by
    have ha : 0 ≤ Real.log ε⁻¹ / η := div_nonneg (Real.log_nonneg aux_sym_3785) hS.hη.le
    rw [hS.aux_sym_9750, show Real.log ε / η = -(Real.log ε⁻¹ / η) by rw [Real.log_inv]; ring, Int.floor_neg]
    congr 1
    exact (Int.natCast_ceil_eq_ceil ha).symm
  rw [hk₀]
  have h_step_32636 : 100 ≤ aux_sym_4159 := by
    rw [h_step_29593]; linarith [sq_nonneg ((AuxStruct76 : ℝ) + 1), (Nat.cast_nonneg aux_sym_9258 : (0 : ℝ) ≤ aux_sym_9258)]
  have h_step_22751 : 5 * ((aux_sym_9258 : ℝ) * n ^ 3 * Real.sqrt (ε * κ)) ≤ aux_sym_4159 * n ^ 3 * Real.sqrt (ε * κ) := by
    have h1 : 5 * (aux_sym_9258 : ℝ) ≤ aux_sym_4159 := by
      rw [h_step_29593]; linarith [sq_nonneg ((AuxStruct76 : ℝ) + 1), (Nat.cast_nonneg aux_sym_9258 : (0 : ℝ) ≤ aux_sym_9258)]
    have h2 : (0 : ℝ) ≤ n ^ 3 * Real.sqrt (ε * κ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  have h32 : 32 * aux_sym_7357.aux_decl_302 sc 9 ≤ aux_sym_4159 * aux_sym_7357.aux_decl_302 sc 9 := mul_le_mul_of_nonneg_right (by linarith) h_step_37501
  have hA2 : (aux_sym_8690 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := LogNs7.aux_le_lem_3981 hS.aux_sym_1209 (h_step_36125 aux_sym_8690 (by omega))
  have h_step_20429 : (0 : ℝ) ≤ Θ ^ (-A) := Real.rpow_nonneg h_step_23845.le _
  refine ⟨(AuxNs5245.mono I ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ le_rfl le_rfl).choose⟩
  ·
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h_step_27767 : (AuxStruct76 : ℝ) * (AuxStruct76 + 1) + 1 ≤ aux_sym_4159 := by
      rw [h_step_29593]; nlinarith only [Nat.cast_nonneg (α := ℝ) AuxStruct76, Nat.cast_nonneg (α := ℝ) aux_sym_9258]
    exact LogNs7.log_le_lem_700 h_step_14462 h_step_9480 h_step_49425 h_step_23650 h_step_4288 (pow_nonneg h_step_41466.le _) h_step_6216 h_step_14058 h_step_52567 h_step_42773 hTm h_step_55274 h_step_19766 h_step_27767
  ·
    linarith
  ·
    linarith [mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ aux_sym_4159 by linarith) aux_sym_9449]
  ·
    have hsq : Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * (n * (Real.log ε⁻¹ + 2)))
        = Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * n * (Real.log ε⁻¹ + 2)) := by rw [mul_assoc]
    linarith
  ·
    linarith
  ·
    linarith
  ·
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith

end aux_sym_10207.Base.AuxNs4700
