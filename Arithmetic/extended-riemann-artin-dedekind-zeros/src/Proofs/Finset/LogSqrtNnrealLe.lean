module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.General.ExpLogNnrealLe6
public import Proofs.General.ExpLogNnrealLe14
public import Proofs.Metric.DistLogSqrtEq2
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist23
public import Proofs.Measure.MeasureDistLogEq6
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.General.ExpLogSqrtLe18

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_40 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    ∀ ζ₁ : ∀ α : σ₀ × Fin (r + 1), ZmodDistLogStruct2 w sc q₁ ((auxDef_13334 r η k₀ α.2).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α)) →
      Le zmodDef_292 (auxDef_4646 q₁ Y.y) (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302)
        ((C * δ₁ + C * em + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_15061, h_step_19795⟩ := ExpLogNs38.log_le_lem_47 hH
  refine ⟨h_step_15061, 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := h_step_19795 ce hce
  refine ⟨c₁ + 2500, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y h_step_44507 h_step_3580
  obtain ⟨hT, hcell⟩ := hc₁ c (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em H
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have h_step_16016 : (100 : ℝ) ≤ Θ := H.step.ge
  have aux_sym_5406 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) H.step.pow_le
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) aux_sym_5406
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact aux_sym_5406
  have h_step_18685 : Θ ^ 20 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786 (by norm_num),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact aux_sym_5406
  have aux_sym_7601 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by nlinarith) key
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names aux_sym_7601
  have aux_sym_2439 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_43705 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_step_10218 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_step_43705.le (one_le_pow₀ aux_sym_9572)) H.fld_1934
  have h_step_7959 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.log_fld_15 aux_sym_7601
  have h_step_20303 : Real.log q₁ ≤ Θ := le_trans (Real.log_le_log h_step_43705 h_step_10218) H.log_fld_15
  have h_step_26243 : (q₁ : ℝ) ≤ q₁ * sc.T ^ 11 := le_mul_of_one_le_right h_step_43705.le (one_le_pow₀ aux_sym_9572)
  have h_step_26158 : (q₁ : ℝ) ≤ q * sc.T ^ 11 := le_trans h_step_10218 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ aux_sym_9572))
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) H.aux_sym_4392.fld_2143
  have h_step_8625 : Real.log sc.T ≤ Θ :=
    le_trans (Real.log_le_log h_step_41466 (le_mul_of_one_le_left aux_sym_4786 h_step_23650)) H.step.hT
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.aux_sym_7409
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have h_step_43370 := (sc.aux_sym_7862 P hP).2
    linarith
  have h_step_15244 : sc.T ^ 20 ≤ (q₁ : ℝ) := by
    have a1 : sc.T ^ 20 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have a2 : sc.T ^ c ≤ (h * sc.T) ^ c := pow_le_pow_left₀ aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786 h_step_23650) c
    have a3 : (h * sc.T) ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
      le_mul_of_one_le_left (pow_nonneg (mul_nonneg (by linarith) aux_sym_4786) _) (one_le_pow₀ hY)
    linarith [H.fld_1625]
  have h_step_38920 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one aux_sym_4786; linarith
  have h_step_30045 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by linarith
  have h_step_7190 : 0 < ⌈sc.T⌉₊ ^ 10 := pow_pos (Nat.cast_pos.mp h_step_30045) 10
  have h_step_24764 : (2048 : ℝ) ≤ sc.T := le_trans (by nlinarith) (le_trans (pow_le_pow_right₀ h_step_36657 (by norm_num : 2 ≤ 2000)) aux_sym_5406)
  have h_step_48168 : ⌈sc.T⌉₊ ^ 10 ≤ q₁ := by
    have : ((⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ q₁ := by
      push_cast
      calc (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_step_30045.le hN2 10
        _ = 1024 * sc.T ^ 10 := by ring
        _ ≤ sc.T ^ 10 * sc.T ^ 10 := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_49552 10)
        _ = sc.T ^ 20 := by ring
        _ ≤ q₁ := h_step_15244
    exact_mod_cast this
  have h_step_36723 : 1 ≤ q₁ / ⌈sc.T⌉₊ ^ 10 := Nat.div_pos h_step_48168 h_step_7190
  haveI : NeZero (q₁ / ⌈sc.T⌉₊ ^ 10) := ⟨by omega⟩
  have h_step_39027 : (1 : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_step_36723
  have h_step_48525 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ q₁ := by
    have hm : q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 ≤ q₁ := Nat.div_mul_le_self q₁ _
    calc ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by
          gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q₁ := by exact_mod_cast hm
  have h2' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    have hlt := Nat.lt_div_mul_add (a := q₁) h_step_7190
    have hlt' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 + (⌈sc.T⌉₊ : ℝ) ^ 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt.le
      push_cast at this
      exact this
    have h_step_16745 : (0 : ℝ) ≤ (⌈sc.T⌉₊ : ℝ) ^ 10 := by positivity
    have h_step_16842 : (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_step_30045.le hN2 10
    have h_step_53901 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc (q₁ : ℝ) ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by nlinarith
      _ ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2 * sc.T) ^ 10 := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2048 * sc.T ^ 10) := by ring
      _ ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (sc.T * sc.T ^ 10) := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by ring
  have h_step_54981 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 4 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)) h_step_48525
  have h_step_3058 : Real.log ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ aux_sym_9572)) h_step_48525))
      h_step_20303
  haveI : NeZero (q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne q) h_step_7190.ne'⟩
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
  have h_step_44939 : Real.log ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_33088 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 1 + Θ := by
      calc Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log (2 * sc.T) := Real.log_le_log h_step_30045 hN2
        _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Θ := add_le_add (le_trans Real.log_two_lt_d9.le (by norm_num)) h_step_8625
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := H.log_fld_15
    push_cast
    nlinarith
  have h_step_46108 : (q₁ : ℝ) ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    refine le_trans h_step_26158 ?_
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_right q h_step_7190
  set q₁' := q₁ / ⌈sc.T⌉₊ ^ 10 with h_step_27606
  set Q₂ := q * ⌈sc.T⌉₊ ^ 10 with h_step_7258
  have h_step_6258 : ∀ i : ℕ, (logNnrealDef_4 r η k₀ i).AuxNs149 r k₀ ⌈Real.log 2 / η⌉ :=
    fun i => DistLogNs3.log_lem_49 r H.fld_2639 H.fld_2681 H.fld_2185 i
  have aux_sym_10974 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
      ∃ ζ : ZmodDistLogStruct2 w sc Q (fun j μ => f ((logNnrealDef_4 r η k₀ i).aux_sym_3831 h η j μ)), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro i f aux_sym_706 hfm hf1 Q _ hQ h_step_28002
    have := (hcell _ (DistLogNs3.of_nnreal_lem_316 (h_step_6258 i) f aux_sym_706 hfm fun x hx => le_trans (hfm hx) hf1)).1 Q hQ h_step_28002
    rwa [DistLogNs3.eq_of_nnreal_lem_412 _ f aux_sym_706] at this
  have h_step_47473 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.AuxNs3805 sc Q (fun j μ => f ((logNnrealDef_4 r η k₀ i).aux_sym_3831 h η j μ))) := by
    intro i f aux_sym_706 hfm hf1 Q _ hQ h_step_28002
    have := (hcell _ (DistLogNs3.of_nnreal_lem_316 (h_step_6258 i) f aux_sym_706 hfm fun x hx => le_trans (hfm hx) hf1)).2 Q hQ h_step_28002
    rwa [DistLogNs3.eq_of_nnreal_lem_412 _ f aux_sym_706] at this
  have nn : ∀ {a b : ℝ≥0}, (a : ℝ) ≤ b → a ≤ b := fun h => NNReal.coe_le_coe.mp h
  have aux_sym_6346 : Monotone fun x : ℝ≥0 => x := monotone_id
  have aux_sym_7235 : Monotone fun x : ℝ≥0 => 1 / 2 * x := fun a b hab => by dsimp only; gcongr
  have mM : Monotone fun x : ℝ≥0 => min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have aux_sym_6263 : Monotone fun x : ℝ≥0 => 1 / 2 * x - 1 / 10 := fun a b hab => by dsimp only; gcongr
  have h_step_46005 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have aux_sym_10064 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_step_13610 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + (1 / 2 * x - 1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_step_2031 : Monotone fun x : ℝ≥0 => 1 / 2 * (x + 1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have h_step_53953 : Monotone fun x : ℝ≥0 => 10 * min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have h_step_33752 : Monotone fun x : ℝ≥0 => 1 / 2 * (min (1 / 2 * x) (1 / 10) + 10 * min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have aux_sym_5053 : (1 / 2 * 1 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have bM : min (1 / 2 * 1 : ℝ≥0) (1 / 10) ≤ 1 := le_trans (min_le_right _ _) (nn (by norm_num))
  have aux_sym_9270 : (1 / 2 * 1 - 1 / 10 : ℝ≥0) ≤ 1 := le_trans tsub_le_self aux_sym_5053
  have h_step_1892 : (1 / 2 * (1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have aux_sym_949 : (1 / 2 * (1 / 2 * 1 + min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have h_step_10184 : (1 / 2 * (1 / 2 * 1 + (1 / 2 * 1 - 1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact tsub_le_self) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 2 * 1) : ℝ≥0) : ℝ) ≤ 1))
  have h_step_35942 : (1 / 2 * (1 + 1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have aux_sym_7225 : (10 * min (1 / 2 * 1) (1 / 10) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((10 * (1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have h_step_52267 : (1 / 2 * (min (1 / 2 * 1) (1 / 10) + 10 * min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _)
      (nn (by norm_num : ((1 / 2 * (1 / 10 + 10 * (1 / 10)) : ℝ≥0) : ℝ) ≤ 1))
  choose ζ₁ hζ₁ using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ rfl aux_sym_6346 (le_refl _) q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_19682 h_step_30234 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) aux_sym_7235 aux_sym_5053 q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_14204 h_step_33659 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) h_step_2031 h_step_35942 q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((1 / 2 : ℝ≥0) • ((logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η +
        (1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η)), aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_45437 h_step_49347 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) mM bM q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ (fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0)),
        aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_30190 h_step_7302 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) aux_sym_6263 aux_sym_9270 q₁' h2' h_step_3058 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁' (fun m μ => ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ - (1 / 10 : ℝ≥0)),
        aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_45317 h_step_24434 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) aux_sym_6263 aux_sym_9270 q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ (fun m μ => ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ - (1 / 10 : ℝ≥0)),
        aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_27995 h_step_2632 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) h_step_46005 h_step_1892 q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η)), aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_39341 h_step_35927 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) aux_sym_10064 aux_sym_949 q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0))), aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_16634 h_step_11865 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) h_step_13610 h_step_10184 q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ - (1 / 10 : ℝ≥0))), aux_sym_7357.ZmodNnrealStruct ζ)
  choose h_step_8131 h_step_6411 using fun α : σ₀ × Fin (r + 1) =>
    (aux_sym_10974 α.2 _ (by simp) h_step_33752 h_step_52267 q₁ h_step_26243 h_step_20303 :
      ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0))),
        aux_sym_7357.ZmodNnrealStruct ζ)
  have aux_sym_5238 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ rfl aux_sym_6346 (le_refl _) q h_step_26158 h_step_7959 : Nonempty (w.AuxNs3805 sc q ((logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η)))
  have aux_sym_4146 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) aux_sym_7235 aux_sym_5053 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η)))
  have h_step_41236 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) h_step_2031 h_step_35942 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q ((1 / 2 : ℝ≥0) • ((logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η +
        (1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η))))
  have h_step_53559 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) mM bM q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q (fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0))))
  have h_step_45305 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) mM bM Q₂ h_step_46108 h_step_44939 :
      Nonempty (w.AuxNs3805 sc Q₂ (fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0))))
  have FS := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) aux_sym_6263 aux_sym_9270 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q (fun m μ => ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ - (1 / 10 : ℝ≥0))))
  have h_step_53314 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) h_step_46005 h_step_1892 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η))))
  have h_step_52244 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) aux_sym_10064 aux_sym_949 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0)))))
  have h_step_39387 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) h_step_13610 h_step_10184 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ - (1 / 10 : ℝ≥0)))))
  have aux_sym_5125 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) h_step_53953 aux_sym_7225 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q ((10 : ℝ≥0) •
        fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0))))
  have h_step_40446 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_47473 α.2 _ (by simp) h_step_33752 h_step_52267 q h_step_26158 h_step_7959 :
      Nonempty (w.AuxNs3805 sc q ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0)))))
  have L1 := Y.upper ζ₁ hζ₁
  have h_step_45781 : Le zmodDef_292 Y.y (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302))
      (δ₁ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) :=
    ⟨L1.1, fun A X h_step_34477 => by simpa only [DistLogNs3.aux_eq_lem_1366] using L1.2 A X h_step_34477⟩
  have N2 := DistLogNs3.of_nnreal_lem_118 (1 / 2) (F := fun α => (ζ₁ α).toAuxStruct302) (G := fun α => (h_step_19682 α).toAuxStruct302)
    (fun α => aux_sym_7357.of_log_nnreal_lem_8 (1 / 2) (Q := q) H.fld_1934 h_step_7959 hT (aux_sym_5238 α).some (aux_sym_4146 α).some (h_step_41236 α).some (h_step_33659 α)
      (hζ₁ α) (h_step_30234 α))
  have L2 := aux_lem_32163 h_step_45781 N2
  have aux_sym_6390 := aux_sym_7357.of_zmod_nnreal_lem_10 (q' := fun _ => q₁) (q₁ := fun _ => q₁) (q₁' := fun _ => q₁') (1 / 10) Y.y
    (AuxStruct302.aux_decl_151 fun α => (h_step_19682 α).toAuxStruct302) L2 Y.mod hT hσ (fun _ => H.fld_1934) (fun _ => h_step_48525) (fun _ => h_step_48525)
  have h_step_54337 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have : (sc.T)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ h_step_41466 (by norm_num)]
      norm_num
      linarith
    exact_mod_cast this
  have h_step_37396 : (1 / 10 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have aux_sym_7669 := aux_sym_7357.log_nnreal_le_lem_21 (q := fun _ : σ₀ × Fin (r + 1) => q₁) (q' := fun _ => q₁') (Q := fun _ => q)
    (a := fun α => (1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) (θ := 1 / 10) h_step_54337 h_step_37396 hT hσ
    h_step_19682 h_step_45437 h_step_30190 h_step_45317 h_step_30234 h_step_49347 h_step_7302 h_step_24434 h_step_27995 h_step_39341 h_step_16634 h_step_2632 h_step_35927 h_step_11865 (fun _ => h_step_54981) (fun _ => H.fld_1934)
    (fun _ => h_step_7959) (fun α => ⟨aux_sym_4146 α, h_step_53559 α, FS α⟩) (fun α => ⟨h_step_53314 α, h_step_52244 α, h_step_39387 α⟩) (fun _ => Q₂)
    (fun _ => hQ₂) (fun _ => h_step_44939) h_step_45305
  have aux_sym_1764 := aux_lem_32163 aux_sym_6390 aux_sym_7669
  have aux_sym_3740 := aux_lem_6993 aux_sym_1764 10
  have aux_sym_6827 : ∀ α : σ₀ × Fin (r + 1), (auxDef_13334 r η k₀ α.2).aux_sym_3831 h η =
      (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (logNnrealDef_4 r η k₀ α.2).aux_sym_3831 h η) m μ) (1 / 10 : ℝ≥0) := by
    intro α
    rw [aux_eq_lem_7594 r H.fld_2639 η k₀ α.2]
    exact DistLogNs3.eq_of_nnreal_lem_412 _ (fun x => 10 * min (1 / 2 * x) (1 / 10)) (by simp) h η
  have aux_sym_9904 := DistLogNs3.of_nnreal_lem_118 (10 : ℝ≥0) (F := fun α => (h_step_45437 α).toAuxStruct302)
    (G := fun α => (DistLogNs3.nnrealDef_136 (aux_sym_6827 α) (h_step_44507 α)).toAuxStruct302)
    (fun α => aux_sym_7357.of_log_nnreal_lem_8 10 (Q := q) H.fld_1934 h_step_7959 hT (h_step_53559 α).some (aux_sym_5125 α).some (h_step_40446 α).some (h_step_6411 α) (h_step_49347 α)
      (DistLogNs3.of_nnreal_lem_396 (aux_sym_6827 α) (h_step_3580 α)))
  have aux_sym_5162 := aux_lem_32163 aux_sym_3740 aux_sym_9904
  have hpi : (AuxStruct302.aux_decl_151 fun α => (DistLogNs3.nnrealDef_136 (aux_sym_6827 α) (h_step_44507 α)).toAuxStruct302) = AuxStruct302.aux_decl_151 fun α => (h_step_44507 α).toAuxStruct302 :=
    congrArg AuxStruct302.aux_decl_151 (funext fun α => DistLogNs3.eq_of_nnreal_lem_325 (aux_sym_6827 α) (h_step_44507 α))
  rw [hpi] at aux_sym_5162
  refine aux_lem_29511 aux_sym_5162 ?_
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    haveI := H.nonempty
    infer_instance
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h_step_4983 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_49526 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_26735 : aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 3 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_47979 : (1000 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
    have a1 : Θ ^ 2 ≤ Θ ^ 20 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    have a2 : (1000 : ℝ) ≤ Θ ^ 20 := by nlinarith
    exact le_trans a2 (le_trans h_step_18685 (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)))
  have h_step_1806 : 1000 * aux_sym_7357.aux_decl_302 sc 3 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
      rw [← Real.rpow_add h_step_41466]
      norm_num
    rw [hsplit, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left h_step_47979 (Real.rpow_nonneg aux_sym_4786 _)
  have h_step_31674 : 0 ≤ aux_sym_10453 := by rw [H.fld_402]; exact Real.rpow_nonneg aux_sym_4786 _
  have h_step_3345 : aux_sym_10453 ≤ sc.T ^ 2 := by
    rw [H.fld_402]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_18868 : aux_sym_406 ((sc.T ^ 9)⁻¹) aux_sym_10453 ≤ 2 * (sc.T ^ 2)⁻¹ :=
    AuxNs5084.aux_le_lem_3611 h_step_49552 (by positivity) le_rfl h_step_31674 h_step_3345
  have h_step_50345 : 0 ≤ aux_sym_406 ((sc.T ^ 9)⁻¹) aux_sym_10453 := Real.sqrt_nonneg _
  have h_step_34305 : h_step_45206 ≤ sc.T := by
    refine le_trans H.fld_795 ?_
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_35900 : sc.T⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hκ : h_step_45206 * aux_sym_406 ((sc.T ^ 9)⁻¹) aux_sym_10453 ≤ 2 * aux_sym_7357.aux_decl_302 sc 3 := by
    calc h_step_45206 * aux_sym_406 ((sc.T ^ 9)⁻¹) aux_sym_10453 ≤ sc.T * (2 * (sc.T ^ 2)⁻¹) := mul_le_mul h_step_34305 h_step_18868 h_step_50345 aux_sym_4786
      _ = 2 * sc.T⁻¹ := by field_simp
      _ ≤ 2 * aux_sym_7357.aux_decl_302 sc 3 := by linarith
  rw [DistLogNs3.sqrt_sum_eq_lem_2 (by positivity), DistLogNs3.sqrt_sum_eq_lem_2 (by positivity)]
  set s := Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
  have f1 : em ≤ em * s := le_mul_of_one_le_right H.fld_2485 hs
  have f2 : aux_sym_7357.aux_decl_302 sc 3 ≤ aux_sym_7357.aux_decl_302 sc 3 * s := le_mul_of_one_le_right h_step_49526 hs
  have aux_sym_2616 : aux_sym_7357.aux_decl_302 sc 2 * s ≤ aux_sym_7357.aux_decl_302 sc 3 * s := mul_le_mul_of_nonneg_right h_step_26735 (by linarith)
  have aux_sym_9157 : 1000 * aux_sym_7357.aux_decl_302 sc 3 * s ≤ aux_sym_7357.aux_decl_302 sc 9 * s := mul_le_mul_of_nonneg_right h_step_1806 (by linarith)
  have aux_sym_3991 : 0 ≤ δ₁ * s := mul_nonneg H.fld_2953 (by linarith)
  push_cast
  nlinarith
end aux_sym_10207.AuxNs259.AuxNs3492
