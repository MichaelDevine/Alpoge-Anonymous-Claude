module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Topology.FilterExpLogIff
public import Proofs.General.ExpLogNnreal3
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.ZMod.ZmodLogNnreal
public import Proofs.Measure.MeasureZmodLogLe6
public import Proofs.Measure.MeasureZmodLogLe3
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist23
public import Proofs.Measure.MeasureDistLogEq6
public import Proofs.Measure.MeasureZmodDist61
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Metric.DistLogSqrtEq2
public import Proofs.Topology.FilterExpLogLe14
public import Proofs.General.ExpLogSqrtLe12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs6398

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter aux_sym_10207.Base

set_option maxHeartbeats 800000 in
theorem aux_lem_2224 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : AuxStruct302 w (aux_sym_5838.Box fun _ : AuxStruct196 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      AuxNs243 y R' D o → AuxNs462 y S Λ e →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e₁) →
      ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 (AuxStruct302.smul 5 (zmod_nnreal_aux_2 (1 / 5) (fun _ : AuxStruct196 κ m => W) y)) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (5 * e₁ + 5 * e + aux_decl_302 sc 9) := by
  obtain ⟨h_step_47002, hC⟩ := FilterExpNs.log_le_lem_87 hH
  refine ⟨h_step_47002, fun ce hce => ?_⟩
  obtain ⟨cS, c₁, hSup⟩ := hC ce hce
  refine ⟨cS + 30, c₁ + cS + 3000, fun C c h_step_27643 hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hSt W _ h_step_31419 h_step_11860 y R' D o U δ e₁ S Λ e h_step_43673 h_step_45504 h_step_21472 h_step_40356 _ho h_step_47370 h_step_49206
    h_step_23298 h_step_24673 hΛ hS h_step_19422 h_step_34647 h_step_36 aux_sym_3024 h_step_1169 hle ζ h_step_54926
  classical
  have hT := hSt.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_16016 : 100 ≤ Θ := hSt.aux_sym_1209
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_7507 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3) ^ 1000 ≤ sc.T := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hSt.fld_2450
    simpa using ExpLogNs29.aux_le_lem_3694 (pow_nonneg h_step_23845 3) aux_sym_4786.le (N := 1000) (by norm_num) h1
  set X := sc.T ^ (1 / 1000 : ℝ) with hX
  have h_step_54353 : 0 ≤ X := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_23477 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_35800 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_39412 : Θ ≤ X := by linarith
  have h_step_33784 : 100 ≤ X := by linarith
  have h_step_1663 : X * X ≤ sc.T := by
    rw [hX, ← Real.rpow_add aux_sym_4786]
    calc sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_15949 : X ≤ sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_step_33784 h_step_54353
    linarith
  have aux_sym_7601 : Θ ≤ sc.T / 4 := by linarith
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hSt.aux_sym_4392.fld_2143
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_23650)
    linarith [hSt.log_fld_11]
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hε0 : 0 < ε := hSt.ε_pos
  have h_step_30850 : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_53910 : (0 : ℝ) < sc.T ^ 10 := pow_pos aux_sym_4786 10
  have h_step_31186 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_step_30850.le h_step_53901) h_step_31419
  have h_step_6928 : Real.log W ≤ Θ := le_trans (Real.log_le_log h_step_30850 h_step_31186) hSt.aux_sym_9794
  have h_step_33903 : Real.log W ≤ sc.T / 4 := by linarith
  have hσ : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ X := by
    have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by simp [AuxStruct196]
    rw [hcard]
    have hm1 : (m : ℝ) + 1 ≤ Θ * Θ := by
      have := mul_le_mul_of_nonneg_right h_step_16016 h_step_23845
      linarith [hSt.fld_2815]
    have := mul_le_mul hSt.fld_1792 hm1 (by positivity) h_step_23845
    linarith
  have hs : Real.sqrt (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ X := by
    calc Real.sqrt (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) h_step_54353
          linarith)
      _ = X := Real.sqrt_sq h_step_54353
  have h_step_17156 : (1 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith [hSt.aux_sym_4997]
  have hM1 : (1 : ℝ) ≤ (16 / ε) ^ m * sc.T ^ cS := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_17156) (one_le_pow₀ aux_sym_9572)
  have aux_sym_7333 : (0 : ℝ) ≤ (16 / ε) ^ m := pow_nonneg (by linarith) _
  have h_step_51852 : (16 / ε) ^ m * sc.T ^ cS ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) aux_sym_7333) h_step_11860
  have hsplit : sc.T ^ c = sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h_step_17854 : sc.T ≤ sc.T ^ (c - cS - 10) := le_self_pow₀ aux_sym_9572 (by omega)
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_2075 : 2 * ((16 / ε) ^ m * sc.T ^ cS) ≤ (W : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ h_step_53910]
    have hn : 0 ≤ (16 / ε) ^ m * sc.T ^ cS * sc.T ^ 10 :=
      mul_nonneg (mul_nonneg aux_sym_7333 (pow_nonneg aux_sym_4786.le _)) h_step_53910.le
    have := mul_le_mul_of_nonneg_left (le_trans aux_sym_10464 h_step_17854) hn
    calc 2 * ((16 / ε) ^ m * sc.T ^ cS) * sc.T ^ 10
        ≤ (16 / ε) ^ m * (sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10)) := by linarith
      _ = (16 / ε) ^ m * sc.T ^ c := by rw [hsplit]
      _ ≤ W := h_step_11860
  set W₁ := ⌊(W : ℝ) / sc.T ^ 10⌋₊ with hW₁
  have h_step_28336 : (16 / ε) ^ m * sc.T ^ cS ≤ W₁ := by
    have := Nat.sub_one_lt_floor ((W : ℝ) / sc.T ^ 10)
    linarith
  have h_step_12542 : 0 < W₁ := by
    have : (0 : ℝ) < W₁ := by linarith
    exact_mod_cast this
  have : NeZero W₁ := ⟨h_step_12542.ne'⟩
  have h_step_32861 : (W₁ : ℝ) * sc.T ^ 10 ≤ W := by
    have := Nat.floor_le (div_nonneg h_step_30850.le h_step_53910.le)
    rwa [le_div_iff₀ h_step_53910] at this
  have h_step_7656 : (W₁ : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h_step_32861
  have h_step_11433 : Real.log W₁ ≤ sc.T / 4 := le_trans (Real.log_le_log (by exact_mod_cast h_step_12542) h_step_7656) h_step_33903
  have h_step_30423 : (W₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) h_step_32861
  set lo : ℝ := ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T with hlo
  have h_step_39594 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have h_step_15823 : lo ≤ (cS + 3) * Θ := by
    have h3 : (cS : ℝ) * Real.log sc.T ≤ cS * Θ := mul_le_mul_of_nonneg_left h_step_8625 h_step_39594
    have h1 := hSt.log_fld_32
    have h2 := hSt.log_fld_42
    rw [hlo]
    linarith
  have h_step_32936 : (cS : ℝ) + 30 ≤ Θ := by
    have h1 := hSt.fld_1783
    have h2 : ((cS + 30 : ℕ) : ℝ) ≤ C := by exact_mod_cast h_step_27643
    push_cast at h2
    linarith
  have h_step_4773 : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  obtain ⟨Q, h_step_18664, h_step_18382, h_step_6071⟩ :=
    ExpLogNs29.log_le_lem_470 (max (max lo (Real.log W + 10 * Real.log sc.T)) 0) (le_max_right _ _)
  have : NeZero Q := ⟨h_step_18664.ne'⟩
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast h_step_18664
  have h_step_46474 : lo ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_18382
  have h_step_24751 : Real.log W + 10 * Real.log sc.T ≤ Real.log Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_18382
  have h_step_25255 : (W : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [← Real.log_le_log_iff (mul_pos h_step_30850 h_step_53910) h_step_17208, Real.log_mul h_step_30850.ne' h_step_53910.ne', Real.log_pow]
    push_cast
    linarith
  have h_step_46009 : 0 ≤ (cS : ℝ) * Θ := mul_nonneg h_step_39594 h_step_23845
  have h_step_54183 : ((cS : ℝ) + 30) * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_step_32936 h_step_23845
  have hA : max (max lo (Real.log W + 10 * Real.log sc.T)) 0 ≤ (cS + 14) * Θ := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have h_step_49029 : Real.log Q ≤ X := by linarith
  have h_step_19921 : Real.log Q ≤ sc.T / 4 := le_trans h_step_49029 h_step_15949
  have h_step_3453 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  obtain ⟨Q₂, h_step_9729, h_step_50756, h_step_52998⟩ :=
    ExpLogNs29.log_le_lem_470 (Real.log Q + 10 * Real.log sc.T) (add_nonneg h_step_3453 (mul_nonneg (by norm_num) h_step_31917))
  have : NeZero Q₂ := ⟨h_step_9729.ne'⟩
  have h_step_11263 : (0 : ℝ) < Q₂ := by exact_mod_cast h_step_9729
  have h_step_46730 : (Q : ℝ) * sc.T ^ 10 ≤ Q₂ := by
    rw [← Real.log_le_log_iff (mul_pos h_step_17208 h_step_53910) h_step_11263, Real.log_mul h_step_17208.ne' h_step_53910.ne', Real.log_pow]
    push_cast
    linarith
  have h_step_24580 : Real.log Q₂ ≤ X := by linarith
  have h_step_49560 : lo ≤ Real.log Q₂ := by linarith
  have h_step_55121 : Real.log Q₂ ≤ sc.T / 4 := le_trans h_step_24580 h_step_15949
  have supp : ∀ (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → (∀ t, t ≤ 1 → f t ≤ 1) → ∀ (α : AuxStruct196 κ m)
      (b : ℕ → ℝ → ℝ≥0), b = (fun j μ => f ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η j μ)) →
      (∀ (Q' : ℕ) [NeZero Q'], lo ≤ Real.log Q' → Real.log Q' ≤ sc.T / 4 → Nonempty (w.AuxNs3805 sc Q' b)) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ' : ZmodDistLogStruct2 w sc q b, ZmodNnrealStruct ζ' := by
    intro f aux_sym_706 hmono h_step_22516 α b hb
    subst hb
    have hP := hSup C c (by omega) B x w sc h η ε Θ m κ kl aux_sym_2565 N R hSt _
      (aux_sym_10207.AuxNs259.AuxNs3492.DistLogNs3.of_nnreal_lem_316 (ExpLogNs29.aux_lem_7886 kl aux_sym_2565 m α.2) f aux_sym_706 hmono h_step_22516)
    rw [aux_sym_10207.AuxNs259.AuxNs3492.DistLogNs3.eq_of_nnreal_lem_412 _ f aux_sym_706] at hP
    exact hP
  have h_step_44521 : ∀ {a b : ℝ≥0}, a ≤ b → ∀ c : ℝ≥0, c * a ≤ c * b := fun h c => mul_le_mul_of_nonneg_left h zero_le
  have h_step_6520 : (1 / 2 : ℝ≥0) * 1 ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h_step_22540 : (1 / 2 : ℝ≥0) * (1 + 1) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h_step_50676 : (5 : ℝ≥0) * (1 / 5) ≤ 1 := le_of_eq (mul_one_div_cancel (by norm_num))
  have h_step_18467 : (1 / 2 : ℝ≥0) * (1 / 5 + 5 * (1 / 5)) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have aux_sym_10768 := fun α : AuxStruct196 κ m => supp (fun t => t) rfl monotone_id (fun t ht => ht) α
    ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η) rfl
  have h_step_10214 := fun α : AuxStruct196 κ m => supp (fun t => min t (1 / 5)) (by simp) (fun a b hab => min_le_min_right _ hab)
    (fun t ht => (min_le_left _ _).trans ht) α (fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5)) rfl
  have h_step_38000 := fun α : AuxStruct196 κ m => supp (fun t => t - 1 / 5) (by simp) (fun a b hab => tsub_le_tsub_right hab _)
    (fun t ht => tsub_le_self.trans ht) α (fun m' μ => (nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ - 1 / 5) rfl
  have h_step_39379 := fun α : AuxStruct196 κ m => supp (fun t => 1 / 2 * t) (by simp) (fun a b hab => h_step_44521 hab _)
    (fun t ht => le_trans (h_step_44521 ht _) h_step_6520) α ((1 / 2 : ℝ≥0) • (nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η)
    (by funext j μ; rfl)
  have h_step_18687 := fun α : AuxStruct196 κ m => supp (fun t => 1 / 2 * (t + min t (1 / 5))) (by simp)
    (fun a b hab => h_step_44521 (add_le_add hab (min_le_min_right _ hab)) _)
    (fun t ht => le_trans (h_step_44521 (add_le_add ht ((min_le_left _ _).trans ht)) _) h_step_22540) α
    ((1 / 2 : ℝ≥0) • ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η +
      fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5))) (by funext j μ; rfl)
  have h_step_12253 := fun α : AuxStruct196 κ m => supp (fun t => 1 / 2 * (t + (t - 1 / 5))) (by simp)
    (fun a b hab => h_step_44521 (add_le_add hab (tsub_le_tsub_right hab _)) _)
    (fun t ht => le_trans (h_step_44521 (add_le_add ht (tsub_le_self.trans ht)) _) h_step_22540) α
    ((1 / 2 : ℝ≥0) • ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η +
      fun m' μ => (nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ - 1 / 5)) (by funext j μ; rfl)
  have aux_sym_4813 := fun α : AuxStruct196 κ m => supp (fun t => 5 * min t (1 / 5)) (by simp)
    (fun a b hab => h_step_44521 (min_le_min_right _ hab) _)
    (fun t _ => le_trans (h_step_44521 (min_le_right _ _) _) h_step_50676) α
    ((5 : ℝ≥0) • fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5)) (by funext j μ; rfl)
  have h_step_5683 := fun α : AuxStruct196 κ m => supp (fun t => 1 / 2 * (min t (1 / 5) + 5 * min t (1 / 5))) (by simp)
    (fun a b hab => h_step_44521 (add_le_add (min_le_min_right _ hab)
      (h_step_44521 (min_le_min_right _ hab) _)) _)
    (fun t _ => le_trans (h_step_44521 (add_le_add (min_le_right _ _)
      (h_step_44521 (min_le_right _ _) _)) _) h_step_18467) α
    ((1 / 2 : ℝ≥0) • ((fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5)) +
      (5 : ℝ≥0) • fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5))) (by funext j μ; rfl)
  choose h_step_40858 h_step_40534 using fun α : AuxStruct196 κ m => (aux_sym_10768 α).2 W h_step_51852 h_step_33903
  choose h_step_49150 h_step_6966 using fun α : AuxStruct196 κ m => (h_step_10214 α).2 W h_step_51852 h_step_33903
  choose h_step_44586 h_step_25168 using fun α : AuxStruct196 κ m => (h_step_38000 α).2 W₁ h_step_28336 h_step_11433
  choose h_step_33576 h_step_38405 using fun α : AuxStruct196 κ m => (h_step_38000 α).2 W h_step_51852 h_step_33903
  choose h_step_39718 h_step_22581 using fun α : AuxStruct196 κ m => (h_step_39379 α).2 W h_step_51852 h_step_33903
  choose h_step_14729 h_step_43173 using fun α : AuxStruct196 κ m => (h_step_18687 α).2 W h_step_51852 h_step_33903
  choose h_step_43552 h_step_45621 using fun α : AuxStruct196 κ m => (h_step_12253 α).2 W h_step_51852 h_step_33903
  choose h_step_3284 h_step_49218 using fun α : AuxStruct196 κ m => (h_step_5683 α).2 W h_step_51852 h_step_33903
  choose h_step_22729 h_step_36561 using fun α : AuxStruct196 κ m => (aux_sym_4813 α).2 W h_step_51852 h_step_33903
  have h_step_54337 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h5 : ((1 / 5 : ℝ≥0) : ℝ) = 5⁻¹ := by norm_num
    rw [h5]
    exact inv_anti₀ (by norm_num) (by linarith [sc.aux_sym_5686])
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h1 : Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (h_step_40858 α).toAuxStruct302) e₁ := hle h_step_40858 h_step_40534
  have h2 := aux_sym_7357.of_zmod_nnreal_lem_10 (q' := fun _ : AuxStruct196 κ m => W) (q₁' := fun _ : AuxStruct196 κ m => W₁) (1 / 5) y
    (AuxStruct302.aux_decl_151 fun α => (h_step_40858 α).toAuxStruct302) h1 aux_sym_3024 hT hσ (fun _ => h_step_31419) (fun _ => h_step_32861) (fun _ => h_step_32861)
  have h3 := aux_sym_7357.log_nnreal_le_lem_21 (q := fun _ : AuxStruct196 κ m => W) (q' := fun _ : AuxStruct196 κ m => W₁) (Q := fun _ : AuxStruct196 κ m => Q)
    (a := fun α => (nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η) (θ := 1 / 5) h_step_54337 hθ hT hσ h_step_40858 h_step_49150 h_step_44586 h_step_33576 h_step_40534 h_step_6966 h_step_25168 h_step_38405
    h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621 (fun _ => h_step_30423) (fun _ => h_step_25255) (fun _ => h_step_49029)
    (fun α => ⟨(aux_sym_10768 α).1 Q h_step_46474 h_step_19921, (h_step_10214 α).1 Q h_step_46474 h_step_19921, (h_step_38000 α).1 Q h_step_46474 h_step_19921⟩)
    (fun α => ⟨(h_step_39379 α).1 Q h_step_46474 h_step_19921, (h_step_18687 α).1 Q h_step_46474 h_step_19921, (h_step_12253 α).1 Q h_step_46474 h_step_19921⟩)
    (fun _ => Q₂) (fun _ => h_step_46730) (fun _ => h_step_24580) (fun α => (h_step_10214 α).1 Q₂ h_step_49560 h_step_55121)
  have h4 := AuxNs207.aux_lem_32163 h2 h3
  have h5 := AuxNs207.aux_lem_6993 h4 5
  have aux_sym_10106 : aux_sym_7087 (AuxStruct302.smul 5 (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (h_step_22729 α).toAuxStruct302)
      (Real.sqrt (∑ _α : AuxStruct196 κ m, ((1 + ((5 : ℝ≥0) : ℝ)) * aux_decl_302 sc 2) ^ 2)) :=
    aux_sym_10207.AuxNs259.AuxNs3492.DistLogNs3.of_nnreal_lem_118 5 fun α =>
      aux_sym_7357.of_log_nnreal_lem_8 5 h_step_25255 h_step_49029 hT ((h_step_10214 α).1 Q h_step_46474 h_step_19921).some ((aux_sym_4813 α).1 Q h_step_46474 h_step_19921).some
        ((h_step_5683 α).1 Q h_step_46474 h_step_19921).some (h_step_49218 α) (h_step_6966 α) (h_step_36561 α)
  have h7 := AuxNs207.aux_lem_32163 h5 aux_sym_10106
  have h_step_7395 : ∀ α : AuxStruct196 κ m, (auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η =
      (5 : ℝ≥0) • fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5) := by
    intro α
    funext j μ
    show aux_sym_2427.aux_sym_3831 _ h η j μ = 5 * min (aux_sym_2427.aux_sym_3831 _ h η j μ) (1 / 5)
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · rw [ExpLogNs29.eq_of_nnreal_lem_399, (le_of_log_lem_34 kl aux_sym_2565 hSt.m_pos hSt.log_fld_28 α.2 j _).2]
    · simp
  have key : ∀ (b : AuxStruct196 κ m → ℕ → ℝ → ℝ≥0),
      (∀ α, b α = (5 : ℝ≥0) • fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5)) →
      ∀ h_step_12993 : ∀ α, ZmodDistLogStruct2 w sc W (b α),
      Le zmodDef_292 (AuxStruct302.smul 5 (zmod_nnreal_aux_2 (1 / 5) (fun _ : AuxStruct196 κ m => W) y)) (AuxStruct302.aux_decl_151 fun α => (h_step_12993 α).toAuxStruct302)
        (5 * e₁ + 5 * e + aux_decl_302 sc 9) := by
    intro b hb h_step_12993
    obtain rfl : b = fun α => (5 : ℝ≥0) • fun m' μ => min ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η m' μ) (1 / 5) :=
      funext hb
    have h_step_21241 : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (h_step_22729 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_12993 α).toAuxStruct302)
        (Real.sqrt (∑ _α : AuxStruct196 κ m, (2 / sc.T) ^ 2)) :=
      aux_sym_7087.aux_decl_151 fun α => aux_sym_7357.of_log_lem_32 h_step_25255 h_step_49029 ((aux_sym_4813 α).1 Q h_step_46474 h_step_19921).some (h_step_22729 α) (h_step_12993 α)
    have h_step_256 := AuxNs207.aux_lem_32163 h7 h_step_21241
    refine AuxNs207.aux_lem_29511 h_step_256 ?_
    have h_step_7756 : 0 ≤ aux_decl_302 sc 2 := Real.rpow_nonneg aux_sym_4786.le _
    rw [aux_sym_10207.AuxNs259.AuxNs3492.DistLogNs3.sqrt_sum_eq_lem_2 (mul_nonneg (by positivity) h_step_7756),
      aux_sym_10207.AuxNs259.AuxNs3492.DistLogNs3.sqrt_sum_eq_lem_2 (div_nonneg (by norm_num) aux_sym_4786.le)]
    have hr := ExpLogNs29.aux_le_lem_8781 aux_sym_9572 h_step_33784 (Real.sqrt_nonneg _) hs hΛ hS
    have h_step_20494 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
    rw [h_step_20494]
    unfold aux_decl_302
    linarith
  exact key _ h_step_7395 ζ

end aux_sym_10207.Base.AuxNs6398
