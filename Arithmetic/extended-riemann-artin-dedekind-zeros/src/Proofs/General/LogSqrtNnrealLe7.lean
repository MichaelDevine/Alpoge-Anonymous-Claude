module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.General.NnrealEq12
public import Proofs.Finset.ExpLogNnrealLe7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_sqrt_le_lem_14 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → aux_sym_2427)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    ∃ (h_step_49150 : ∀ α, ZmodDistLogStruct2 w sc q ((nnrealDef_27 (a α) (1 / 2)).aux_sym_3831 h η))
      (h_step_44586 : ∀ α, ZmodDistLogStruct2 w sc q₂ ((nnrealDef_143 (a α) (1 / 2)).aux_sym_3831 h η)),
    (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_49150 α)) ∧ (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_44586 α)) ∧
    aux_sym_7087 (aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) Y.y) (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302))
      ((e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_15782, hG⟩ := ExpLogNs2.log_le_lem_740 hH
  refine ⟨max h_step_15782 20, fun ce hce => ?_⟩
  obtain ⟨cG, aux_sym_4071⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  have h_step_12304 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_step_38224 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_32086 := aux_sym_4071 c (le_trans (le_max_left _ _) hc)
  have h_step_16016 : (100 : ℝ) ≤ Θ := H.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have aux_sym_5406 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 h_step_38224) H.step.pow_le
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4295 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ h_step_36657 (by norm_num)) aux_sym_5406
  have h_step_18324 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := by
    unfold aux_sym_7357.auxDef_12108
    refine ⟨?_, le_trans H.step.aux_sym_4386 key, ?_⟩
    · calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_step_36657 (by norm_num)
        _ ≤ sc.T := aux_sym_5406
    · rw [H.aux_sym_4392.aux_sym_3761, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg aux_sym_4786.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)
  have h_step_52940 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_31138 : (q₃ : ℝ) ≤ q₁' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) H.fld_41
  have h_step_25743 : (q₁' : ℝ) ≤ q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) H.fld_330
  have h_step_43962 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) H.fld_50
  have h_step_47423 : (q₃ : ℝ) ≤ q₂ := h_step_31138.trans h_step_25743
  have h_step_49915 : (q₃ : ℝ) ≤ q := h_step_47423.trans h_step_43962
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_21086 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_step_14373 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) h_step_21086.le) H.fld_50
  have hlq : Real.log q ≤ Θ := H.log_fld_15
  have h_step_15093 : Real.log q₂ ≤ Θ := (Real.log_le_log h_step_21086 h_step_43962).trans H.log_fld_15
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) H.aux_sym_4392.fld_2143
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h1)
      _ ≤ Θ := H.step.hT
  have h_step_11388 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_step_7190, h_step_33088⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le aux_sym_4786 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one aux_sym_4786.le; linarith
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le aux_sym_4786 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) aux_sym_4786.ne'
      _ ≤ 1 + Θ := by linarith
  have h_step_45970 : 0 < N := Nat.cast_pos.mp h_step_7190
  obtain ⟨Q, h_step_17208, hQ, h_step_51971⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos h_step_45970 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le hN1 10) aux_sym_2439.le
    · push_cast
      rw [Real.log_mul aux_sym_2439.ne' (pow_ne_zero _ h_step_7190.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  have h_step_18664 : (0 : ℝ) < Q := Nat.cast_pos.mpr h_step_17208
  obtain ⟨Q₂, h_step_11263, hQ₂, h_step_31761⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos h_step_17208 (pow_pos h_step_45970 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le hN1 10) h_step_18664.le
    · push_cast
      rw [Real.log_mul h_step_18664.ne' (pow_ne_zero _ h_step_7190.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨h_step_11263.ne'⟩
  have h_step_28002 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_44418 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_27354 : (q₃ : ℝ) ≤ Q := h_step_49915.trans (le_trans (le_mul_of_one_le_right aux_sym_2439.le h_step_53901) hQ)
  have h_step_9060 : (q₃ : ℝ) ≤ Q₂ := h_step_27354.trans (le_trans (le_mul_of_one_le_right h_step_18664.le h_step_53901) hQ₂)
  have aux_sym_935 : ∀ P : aux_sym_2427, P.AuxNs149 m 0 (logDef_54 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.aux_sym_3831 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : ZmodDistLogStruct2 w sc Q' f, aux_sym_7357.ZmodNnrealStruct ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_step_32086 Θ B x w sc h η (Fintype.card σ) m q₃ H.aux_sym_4392 H.step H.aux_sym_2600 H.fld_2730 P hP).1 Q' h1 h2
  have h_step_13910 : ∀ P : aux_sym_2427, P.AuxNs149 m 0 (logDef_54 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.aux_sym_3831 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AuxNs3805 sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_step_32086 Θ B x w sc h η (Fintype.card σ) m q₃ H.aux_sym_4392 H.step H.aux_sym_2600 H.fld_2730 P hP).2 Q' h1
      (h2.trans h_step_51316)
  have ha := H.aux_sym_2448
  obtain ⟨ζ, hζ, h_step_42453⟩ := Y.aux_sym_3679
  suffices h_step_2030 : ∀ (am ar : σ → ℕ → ℝ → ℝ≥0),
      am = (fun α j μ => min ((a α).aux_sym_3831 h η j μ) (1 / 2)) →
      ar = (fun α j μ => (a α).aux_sym_3831 h η j μ - 1 / 2) →
      ∃ (h_step_49150 : ∀ α, ZmodDistLogStruct2 w sc q (am α)) (h_step_44586 : ∀ α, ZmodDistLogStruct2 w sc q₂ (ar α)),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_49150 α)) ∧ (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_44586 α)) ∧
        aux_sym_7087 (aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) Y.y)
          (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302))
          ((e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card σ)) by
    exact h_step_2030 (fun α => (nnrealDef_27 (a α) (1 / 2)).aux_sym_3831 h η) (fun α => (nnrealDef_143 (a α) (1 / 2)).aux_sym_3831 h η)
      (funext fun α => aux_sym_3153.aux_sym_7372 _ _ _ _) (funext fun α => aux_sym_3153.eq_of_nnreal_lem_312 _ _ _ _)
  intro am ar ham aux_sym_9696
  subst ham aux_sym_9696
  choose h_step_49150 h_step_6966 using fun α => aux_sym_935 _ (aux_sym_3153.aux_sym_2432 (ha α) (1 / 2)) _
    (aux_sym_3153.aux_sym_7372 (a α) (1 / 2) h η) q h_step_49915 hlq
  choose h_step_44586 h_step_25168 using fun α => aux_sym_935 _ (aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 2)) _
    (aux_sym_3153.eq_of_nnreal_lem_312 (a α) (1 / 2) h η) q₂ h_step_47423 h_step_15093
  choose h_step_33576 h_step_38405 using fun α => aux_sym_935 _ (aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 2)) _
    (aux_sym_3153.eq_of_nnreal_lem_312 (a α) (1 / 2) h η) q h_step_49915 hlq
  choose h_step_39718 h_step_22581 using fun α => aux_sym_935 _ (aux_sym_3153.aux_sym_9189 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (aux_sym_3153.eq_of_nnreal_lem_497 (1 / 2) (a α) h η) q h_step_49915 hlq
  choose h_step_14729 h_step_43173 using fun α => aux_sym_935 _ (aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_3153.aux_sym_2432 (ha α) (1 / 2))) _
    (aux_sym_3153.nnreal_lem_45 (a α) (1 / 2) h η) q h_step_49915 hlq
  choose h_step_43552 h_step_45621 using fun α => aux_sym_935 _ (aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 2))) _
    (aux_sym_3153.nnreal_lem_21 (a α) (1 / 2) h η) q h_step_49915 hlq
  have h_step_15280 := fun α => And.intro (h_step_13910 _ (ha α) _ rfl Q h_step_27354 h_step_28002)
    (And.intro (h_step_13910 _ (aux_sym_3153.aux_sym_2432 (ha α) (1 / 2)) _ (aux_sym_3153.aux_sym_7372 (a α) (1 / 2) h η) Q h_step_27354 h_step_28002)
      (h_step_13910 _ (aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 2)) _ (aux_sym_3153.eq_of_nnreal_lem_312 (a α) (1 / 2) h η) Q h_step_27354 h_step_28002))
  have h_step_11898 := fun α => And.intro
    (h_step_13910 _ (aux_sym_3153.aux_sym_9189 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (aux_sym_3153.eq_of_nnreal_lem_497 (1 / 2) (a α) h η) Q h_step_27354 h_step_28002)
    (And.intro (h_step_13910 _ (aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_3153.aux_sym_2432 (ha α) (1 / 2))) _
        (aux_sym_3153.nnreal_lem_45 (a α) (1 / 2) h η) Q h_step_27354 h_step_28002)
      (h_step_13910 _ (aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 2))) _
        (aux_sym_3153.nnreal_lem_21 (a α) (1 / 2) h η) Q h_step_27354 h_step_28002))
  have h_step_22697 := fun α => h_step_13910 _ (aux_sym_3153.aux_sym_2432 (ha α) (1 / 2)) _
    (aux_sym_3153.aux_sym_7372 (a α) (1 / 2) h η) Q₂ h_step_9060 h_step_44418
  have h_step_25351 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.aux_sym_5686
    norm_num at h1 ⊢
    linarith
  have hsplit := aux_sym_7357.log_nnreal_le_lem_13 (w := w) (sc := sc) (q := fun _ : σ => q) (q' := fun _ : σ => q₂)
    (Q := fun _ : σ => Q) (a := fun α => (a α).aux_sym_3831 h η) (θ := 1 / 2) h_step_25351 (by norm_num) h_step_50137 h_step_52940
    ζ h_step_49150 h_step_44586 h_step_33576 hζ h_step_6966 h_step_25168 h_step_38405 h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621 (fun _ => h_step_14373) (fun _ => hQ) (fun _ => h_step_28002)
    h_step_15280 h_step_11898 (fun _ : σ => Q₂) (fun _ => hQ₂) (fun _ => h_step_44418) h_step_22697
  have h_step_35130 := aux_sym_7357.aux_sym_7087.zmod_nnreal_aux (q' := fun _ : σ => q₂) (1 / 2) h_step_42453
  have h_step_1806 : aux_sym_7357.auxDef_10536 sc ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  refine ⟨h_step_49150, h_step_44586, h_step_6966, h_step_25168, fun X hX => ?_⟩
  refine (dist_triangle _ ((aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y X) _).trans
    ((add_le_add (h_step_35130 X hX) (hsplit X hX)).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h_step_1806 hs)

end aux_sym_10207.AuxNs259.aux_sym_6797
