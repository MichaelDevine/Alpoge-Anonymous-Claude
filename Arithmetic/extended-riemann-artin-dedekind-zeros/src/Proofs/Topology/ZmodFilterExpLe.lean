module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Measure.MeasureLogNnrealLe9
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasureZmodLogLe3
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureFilterNnrealEq6
public import Proofs.Topology.ZmodFilterLog2
public import Proofs.Finset.ExpLogNnreal9
public import Proofs.General.ExpLogNnrealLe15

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs2239

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77

theorem exp_log_le_lem_129 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286)
    (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N], ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (AuxStruct196 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc Q ((auxDef_12788 η m α.2).aux_sym_3831 h η),
          Le (zmodFinsetDef_27 𝓔 N Q) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R)
            (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ cs ≤ N →
          ((aux_sym_8737 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 hS.aux_sym_7090 kl kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
          Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) e₁) →
      AuxNs462 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) S Λ e → AuxNs243 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) R' D o →
      aux_sym_7357.AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η) (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + aux_sym_7357.aux_decl_302 sc 9) := by
  classical
  refine ⟨0, fun ce _ aux_sym_8737 cs => ?_⟩
  obtain ⟨aux_sym_9789, hE⟩ := ExpLogNs27.log_le_lem_199 hH ce
  refine ⟨1, max aux_sym_9789 20000, ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS 𝓔 h_step_54327 U δ e₁ S Λ e R' D o h_step_21492 aux_sym_8118 aux_sym_3777 hS1 hS2 h_step_24673 h_step_25591 hD0 hD1
    hR1 h_step_2433 hδ he₁ he ho h_step_16022 h_step_55414 h_step_42423 h_step_30754
  set c : ℕ := max aux_sym_9789 20000 with h_step_47321
  have h_step_34580 : aux_sym_9789 ≤ c := le_max_left _ _
  have hc : 20000 ≤ c := le_max_right _ _
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have aux_sym_5406 : Θ ^ c ≤ sc.T := hS.fld_2450
  have hTi : aux_sym_7357.auxDef_12108 sc := hS.aux_sym_4140
  have aux_sym_9278 : (3 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTi.1)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) aux_sym_9278
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_8625 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    have := Real.exp_one_lt_d9
    linarith
  have h_step_7883 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ h_step_36657 hk) aux_sym_5406
  have h_step_40754 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := ExpLogNs7.aux_le_lem_3694 (a := Θ ^ 3) (T := sc.T) 1000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact h_step_7883 _ (by omega))
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have h_step_31806 : Θ ^ 10 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have := ExpLogNs7.aux_le_lem_3694 (a := Θ ^ 10) (T := sc.T) 2000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact h_step_7883 _ (by omega))
    rwa [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] at this
  have h_step_40277 : (80000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_16016 10)) h_step_31806
  have hyz : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_11475 : Real.log sc.T ≤ 2000 * sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log (sc.T ^ (1 / 2000 : ℝ)) = (1 / 2000) * Real.log sc.T := Real.log_rpow aux_sym_4786 _
    have h2 := Real.log_le_sub_one_of_pos (show 0 < sc.T ^ (1 / 2000 : ℝ) by linarith)
    linarith
  have h_step_16264 : 40 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hyz, sq]
    have h1 := mul_le_mul_of_nonneg_right h_step_40277 (by linarith : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ))
    linarith
  have hy0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have he1 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_35058 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    simp only [aux_sym_7357.aux_decl_302]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_3532 : 2 * aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    simp only [aux_sym_7357.aux_decl_302]
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) =
        sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := by
      rw [← Real.rpow_add aux_sym_4786]
      congr 1
      ring
    have aux_sym_1561 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have hp0 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg aux_sym_4786.le _
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)) aux_sym_1561) hp0
    linarith
  have hε0 : 0 < ε := hS.ε_pos
  have h_step_9480 : 0 < κ := by
    rw [hS.fld_690]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hε0) 2)
  haveI : Nonempty (AuxStruct196 κ m) := ⟨(⟨0, h_step_9480⟩, 0)⟩
  have hσ : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
      simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [hcard]
    have hk := hS.fld_1792
    have hm := hS.fld_2815
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_step_23845
    have aux_sym_10106 : Θ + 1 ≤ Θ * Θ := by linarith [mul_le_mul_of_nonneg_right h_step_16016 h_step_23845]
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left aux_sym_10106 h_step_23845) (le_of_eq (by ring))
    linarith
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (AuxStruct196 κ m)) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card (AuxStruct196 κ m) := Fintype.card_pos
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 := hS.aux_sym_3267
    have ha : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) := by
      apply one_le_pow₀
      rw [Nat.cast_one, one_div]
      exact (one_le_inv₀ hε0).2 (by linarith [hS.aux_sym_4997])
    have hb : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ (1 : ℕ) := by
      rw [pow_one]
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast h_step_9480
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have aux_sym_514 : (2 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
    have hab : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha hb
    calc (2 : ℝ) ≤ sc.T ^ c := aux_sym_514
      _ ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) * sc.T ^ c :=
          le_mul_of_one_le_left (pow_nonneg aux_sym_4786.le c) hab
      _ ≤ N := h1
  have hA1 : (1 : ℝ) ≤ (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 := by
    obtain ⟨e0, he0⟩ := h_step_54327.1
    have hb := h_step_54327.2.2 (⟨e0, he0⟩, fun _ => 1) (⟨0, h_step_9480⟩, 0)
    have h_step_10870 : 2 ≤ N := by exact_mod_cast hN2
    haveI : Fact (1 < N) := ⟨by omega⟩
    have aux_sym_8036 : finsetDef_400 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_step_9480⟩, 0) ≠ 0 := by
      show (N : ℤ) * e0 (⟨0, h_step_9480⟩, 0) + (((1 : ZMod N).val : ℕ) : ℤ) ≠ 0
      rw [ZMod.val_one]
      intro h0
      have hd : (N : ℤ) ∣ 1 := ⟨-(e0 (⟨0, h_step_9480⟩, 0)), by push_cast at h0; linear_combination h0⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
    have h1 : (1 : ℝ) ≤ |((finsetDef_400 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_step_9480⟩, 0) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs aux_sym_8036
    linarith
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.aux_sym_4392.fld_2143
  have h_step_36435 : sc.T ≤ h * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
  have h_step_47340 : sc.T ^ 4 ≤ (h * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ aux_sym_4786.le h_step_36435 4) (pow_le_pow_right₀ (by linarith) (by omega))
  have h_step_41256 : 0 ≤ (h * sc.T) ^ c := le_trans (by positivity) h_step_47340
  have hlo : (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (le_mul_of_one_le_left h_step_41256 hA1) h_step_21492
  have hΓ : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc1 : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) = (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (AuxStruct196 κ m) := by
      simp [aux_sym_8954, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have h_step_4308 : (0 : ℝ) < 𝓔.card := by exact_mod_cast h_step_54327.1.card_pos
    have aux_sym_6804 : (0 : ℝ) < N := by linarith
    rw [hc1, Real.log_mul h_step_4308.ne' (by positivity), Real.log_pow]
    linarith
  have hU' : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_20624 : ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.AuxNs3805 sc Q ((auxDef_12788 η m i).aux_sym_3831 h η)) :=
    fun Q _ => hE c h_step_34580 1 B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS Q
  haveI : Nonempty ↥𝓔 := h_step_54327.1.to_subtype
  obtain ⟨y₀, hy₀⟩ : ∃ y : AuxStruct302 w (AuxStruct196 κ m → ZMod N), y = push (aux_sym_254 (Equiv.prodComm (AuxStruct196 κ m → ZMod N) ↥𝓔)
      (AuxNs207.aux_lem_18682 _) (nnreal_aux (5 * m : ℝ≥0) Prod.fst (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R))) := ⟨_, rfl⟩
  have h_step_46904 : aux_sym_7357.AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) (AuxStruct302.smul ((m : ℝ≥0)⁻¹) y₀)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + aux_sym_7357.aux_decl_302 sc 6 + 2 * aux_sym_7357.aux_decl_302 sc 1) := by
    intro Q _ hQq h_step_37700 J
    obtain ⟨e₀, he₀⟩ : ∃ k : ℕ, k = ⌊U / Real.log 2⌋₊ := ⟨_, rfl⟩
    obtain ⟨Q₀, h_step_38679⟩ : ∃ Q' : ℕ, Q' = 2 ^ e₀ := ⟨_, rfl⟩
    haveI : NeZero Q₀ := ⟨by rw [h_step_38679]; exact pow_ne_zero _ two_ne_zero⟩
    have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_step_24669 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h_step_23455 : 0 ≤ U := le_trans (by positivity) aux_sym_8118
    have h_step_52877 : Real.log (Q₀ : ℝ) = e₀ * Real.log 2 := by
      rw [h_step_38679, Nat.cast_pow, Real.log_pow]
      norm_num
    have h_step_54957 : Real.log (Q₀ : ℝ) ≤ U := by
      rw [h_step_52877]
      have h1 : (e₀ : ℝ) ≤ U / Real.log 2 := by
        rw [he₀]
        exact Nat.floor_le (div_nonneg h_step_23455 aux_sym_7560.le)
      calc (e₀ : ℝ) * Real.log 2 ≤ U / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right h1 aux_sym_7560.le
        _ = U := div_mul_cancel₀ U aux_sym_7560.ne'
    have h_step_47191 : U - 1 ≤ Real.log (Q₀ : ℝ) := by
      rw [h_step_52877]
      have h1 : U / Real.log 2 < e₀ + 1 := by
        rw [he₀]
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ aux_sym_7560] at h1
      linarith
    have h_step_11051 := h_step_37700 (⟨0, h_step_9480⟩, 0)
    have h_step_44408 : 3 * sc.n * Real.log sc.Y ≤ Real.log (Q₀ : ℝ) := by linarith [h_step_11051.1, h_step_11051.2]
    have h_step_20239 : (0 : ℝ) < Q₀ := by
      rw [h_step_38679]
      positivity
    have h_step_34952 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ Q₀ := ExpLogNs7.exp_le_of_log_lem_14 h_step_20239 h_step_44408
    have h_step_13054 : (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Q₀ := le_trans h_step_21492 h_step_34952
    have h_step_32364 : (h * sc.T) ^ c ≤ Q₀ := le_trans hlo h_step_34952
    have h_step_19029 : Real.log (Q₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have J₀ : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc Q₀ ((auxDef_12788 η m α.2).aux_sym_3831 h η) :=
      fun α => Classical.choice (h_step_20624 Q₀ h_step_32364 h_step_44408 h_step_19029 α.2)
    have H1 := h_step_16022 Q₀ ⟨e₀, h_step_38679⟩ h_step_13054 h_step_44408 h_step_54957 J₀
    have hex₀ : ∀ (Q' : ℕ) [NeZero Q'], Q₀ ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        ∀ α : AuxStruct196 κ m, Nonempty (w.AuxNs3805 sc Q' ((auxDef_12788 η m α.2).aux_sym_3831 h η)) := by
      intro Q' _ hQQ' h_step_44366 α
      have h1 : (Q₀ : ℝ) ≤ Q' := by exact_mod_cast hQQ'
      exact h_step_20624 Q' (le_trans h_step_32364 h1) (le_trans h_step_44408 (Real.log_le_log h_step_20239 h1)) h_step_44366 α.2
    have ht : ∀ (γ : aux_sym_8954 𝓔 N) (α : AuxStruct196 κ m), (|((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)|) * sc.T ^ 4 ≤ Q₀ := by
      intro γ α
      have hb := h_step_54327.2.2 (γ.1, 0) α
      have hr : finsetDef_400 𝓔 N (γ.1, 0) α = (N : ℤ) * γ.1.1 α := by simp [finsetDef_400]
      rw [hr] at hb
      have h1 : |((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)| = |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| := by
        push_cast
        exact abs_neg _
      rw [h1]
      calc |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| * sc.T ^ 4
          ≤ (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c :=
            mul_le_mul_of_nonneg_left h_step_47340 (by linarith)
        _ ≤ Q₀ := h_step_13054
    have H2 := ZmodFilterNs5.zmod_of_log_nnreal_lem_3 (p := fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) hTi hσ hΓ Q₀
      (by linarith) (by linarith) hex₀ J₀ (fun (γ : aux_sym_8954 𝓔 N) (α : AuxStruct196 κ m) => -((N : ℤ) * γ.1.1 α)) ht 5
      (by norm_num)
    have h_step_14968 := aux_lem_6993 H2 (m : ℝ≥0)
    have hiff : ∀ a a' : aux_sym_8954 𝓔 N, (fun (γ : aux_sym_8954 𝓔 N) (α : AuxStruct196 κ m) => -((N : ℤ) * γ.1.1 α)) a =
        (fun (γ : aux_sym_8954 𝓔 N) (α : AuxStruct196 κ m) => -((N : ℤ) * γ.1.1 α)) a' ↔ a.1 = a'.1 := by
      intro a a'
      have aux_sym_6804 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      constructor
      · intro hh
        apply Subtype.ext
        funext α
        have h1 := congrFun hh α
        simp only [neg_inj] at h1
        exact mul_left_cancel₀ aux_sym_6804 h1
      · intro hh
        funext α
        simp only [hh]
    have h_step_20706 : nnreal_aux (5 * m : ℝ≥0) Prod.fst (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) =
        add (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) (aux_sym_86.nnrealDef_222 (5 * m : ℝ≥0) (Prod.fst : aux_sym_8954 𝓔 N → ↥𝓔)) :=
      MeasureFilterNs11.aux_eq_lem_9321 rfl
    have h_step_31487 : nnreal_aux (5 * m : ℝ≥0) Prod.fst (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) =
        add (AuxStruct302.smul (m : ℝ≥0) (aux_sym_86.nnrealDef_222 (w := w) 5
          (fun (γ : aux_sym_8954 𝓔 N) (α : AuxStruct196 κ m) => -((N : ℤ) * γ.1.1 α)))) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) := by
      apply MeasureFilterNs11.aux_eq_lem_9321
      funext X
      show (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R).Y X ⊞₂ (5 * m : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (X o).1) =
        (m : ℝ≥0) • ((5 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53
          (fun o => (fun (γ : aux_sym_8954 𝓔 N) (α : AuxStruct196 κ m) => -((N : ℤ) * γ.1.1 α)) (X o))) ⊞₂
          (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R).Y X
      rw [aux_sym_10020.aux_sym_7494, smul_smul, mul_comm (m : ℝ≥0) 5]
      congr 2
      exact (ExpLogNs7.aux_eq_lem_15379 X _ (Prod.fst : aux_sym_8954 𝓔 N → ↥𝓔) hiff).symm
    have h₁ : Le (zmodFinsetDef_27 𝓔 N Q₀) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302))
        (nnreal_aux (5 * m : ℝ≥0) Prod.fst (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R))
        (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m))) := by
      rw [h_step_20706]
      exact aux_lem_278 H1 _
    have h₂ : Le (fun (B : AuxStruct196 κ m → ZMod Q₀) (γ : aux_sym_8954 𝓔 N) α => B α + (((-((N : ℤ) * γ.1.1 α)) : ℤ) : ZMod Q₀))
        (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302))
        (nnreal_aux (5 * m : ℝ≥0) Prod.fst (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R)) ((m : ℝ≥0) * aux_sym_7357.aux_decl_302 sc 6) := by
      rw [h_step_31487]
      exact aux_lem_278 h_step_14968 _
    have h₃ := aux_lem_6171 h₁ h₂
    have h₄ := aux_lem_28672 h₃ (AuxNs207.aux_lem_18682 (Equiv.prodComm (AuxStruct196 κ m → ZMod N) ↥𝓔))
    have h₅ : Le zmodDef_292 (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)) y₀
        (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)) + (m : ℝ≥0) * aux_sym_7357.aux_decl_302 sc 6) := by
      rw [hy₀]
      refine aux_lem_29895 (fun a p => ?_) h₄
      funext α
      simp only [zmodFinsetDef_27, finsetDef_400, zmodDef_292, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      push_cast
      ring
    have h₆ := aux_lem_6993 h₅ ((m : ℝ≥0)⁻¹)
    have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.m_pos; omega)
    have aux_sym_4595 : AuxStruct302.smul ((m : ℝ≥0)⁻¹) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)) =
        AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302 := by
      apply MeasureFilterNs11.aux_eq_lem_9321
      funext X
      show (m : ℝ≥0)⁻¹ • (m : ℝ≥0) • _ = _
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [aux_sym_4595] at h₆
    have h₇ : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) (AuxStruct302.smul ((m : ℝ≥0)⁻¹) y₀)
        ((δ + aux_sym_7357.aux_decl_302 sc 6) * Real.sqrt (Fintype.card (AuxStruct196 κ m))) := by
      refine aux_lem_29511 h₆ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      have h_step_54061 : (m : ℝ) ≠ 0 := by positivity
      have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
      have hs0 : 0 ≤ Real.sqrt (Fintype.card (AuxStruct196 κ m)) := Real.sqrt_nonneg _
      have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have h_step_9154 : 0 ≤ (m : ℝ)⁻¹ := by positivity
      have hds : 0 ≤ δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)) := mul_nonneg hδ hs0
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      calc (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)) + m * aux_sym_7357.aux_decl_302 sc 6)
          = (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m))) + aux_sym_7357.aux_decl_302 sc 6 := by
            rw [mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ h_step_54061, one_mul]
        _ ≤ δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)) + aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (AuxStruct196 κ m)) := by
            have h1 := mul_le_of_le_one_left hds hmi
            have h2 := le_mul_of_one_le_right h_step_24773 hM1
            linarith
        _ = (δ + aux_sym_7357.aux_decl_302 sc 6) * Real.sqrt (Fintype.card (AuxStruct196 κ m)) := by ring
    have hq4 : ∀ α : AuxStruct196 κ m, ((fun _ : AuxStruct196 κ m => N) α : ℝ) * sc.T ^ 4 ≤ Q α := by
      intro α
      have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hQq α)
    have h_step_12739 : ∀ α : AuxStruct196 κ m, (Q α : ℝ) * sc.T ^ 4 ≤ ((fun _ : AuxStruct196 κ m => Q₀) α : ℝ) := by
      intro α
      have h_step_17494 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hpos : (0 : ℝ) < Q α * sc.T ^ 4 := by positivity
      show (Q α : ℝ) * sc.T ^ 4 ≤ Q₀
      rw [← Real.log_le_log_iff hpos h_step_20239, Real.log_mul h_step_17494.ne' (by positivity), Real.log_pow]
      have := (h_step_37700 α).2
      push_cast
      linarith
    exact aux_sym_7357.aux_lem_32676 (Q₀ := fun _ : AuxStruct196 κ m => Q₀) (Q := Q) hTi hσ (AuxStruct302.smul ((m : ℝ≥0)⁻¹) y₀)
      (fun _ => h_step_19029) J₀ h₇ hq4 h_step_12739 J
  have hA2 := aux_sym_7357.of_zmod_log_lem_16 hTi hσ hU' ((5 : ℝ≥0)⁻¹) (AuxStruct302.smul ((m : ℝ≥0)⁻¹) y₀)
    (fun Q _ _ h_step_37700 α => by
      have h_step_17208 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      exact h_step_20624 (Q α) (le_trans hlo (ExpLogNs7.exp_le_of_log_lem_14 h_step_17208 (h_step_37700 α).1)) (h_step_37700 α).1
        (le_trans (h_step_37700 α).2 hU') α.2) h_step_46904
  have hp : (fun α : AuxStruct196 κ m => (5 : ℝ≥0)⁻¹ • (auxDef_12788 η m α.2).aux_sym_3831 h η) =
      fun α => (auxDef_3719 η m α.2).aux_sym_3831 h η := by
    funext α j μ
    simp only [Pi.smul_apply, smul_eq_mul, aux_sym_2427.aux_sym_3831, auxDef_3719]
    split_ifs <;> simp [div_eq_inv_mul]
  have hy : AuxStruct302.smul ((5 : ℝ≥0)⁻¹) (AuxStruct302.smul ((m : ℝ≥0)⁻¹) y₀) = zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R := by
    apply MeasureFilterNs11.aux_eq_lem_9321
    funext X
    rw [hy₀]
    show (5 : ℝ≥0)⁻¹ • (m : ℝ≥0)⁻¹ • _ = ((5 * m : ℝ≥0))⁻¹ • _
    rw [smul_smul, mul_inv]
  rw [hp, hy] at hA2
  unfold aux_sym_7357.AuxNs6750 at hA2 ⊢
  intro Q _ hQq h_step_37700 J
  refine aux_lem_29511 (hA2 Q hQq h_step_37700 J) ?_
  have hs0 : 0 ≤ Real.sqrt (Fintype.card (AuxStruct196 κ m)) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hs0
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Nat.cast_one, one_mul]
  linarith

end aux_sym_10207.Base.AuxNs2239
