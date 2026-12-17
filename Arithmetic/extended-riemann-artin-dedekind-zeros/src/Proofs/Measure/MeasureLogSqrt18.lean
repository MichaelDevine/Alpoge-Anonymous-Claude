module
public import Proofs.Measure.MeasureZmodLog26
public import Proofs.Measure.MeasureZmodPrimeEqZero3
public import Proofs.Measure.MeasureNnrealLe5
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_4 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k)) →
    (∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k) → (∀ α j k, ¬ AuxNs259.expDef_75 η k → h_step_51540 α j k = 0) →
    (∀ α j k, AuxNs259.expDef_28 η β k → h_step_51540 α j k = AuxNs259.aux_sym_165 r α.2 j k) →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_step_38513 ≤ Real.log Q → Real.log Q ≤ US → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' →
    2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AuxNs3805 sc Q ((h_step_51540 α).aux_sym_3831 h η),
      ∀ J' : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q' ((auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η),
        aux_sym_7087 (auxDef_9483 h Q' R₀ (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
          (AuxStruct302.aux_decl_151 fun x => (J' x).toAuxStruct96.toAuxStruct302) ((C * aux_sym_7357.aux_decl_302 sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) + C * aux_sym_7357.aux_decl_302 sc 7 + C / (aux_sym_9400 h * aux_sym_3513 β r))

namespace MeasureLogNs6

theorem aux_lem_17280 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (h' : aux_sym_7087 y' y'' e') : aux_sym_7087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_lem_23025 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e : ℝ}
    (h : aux_sym_7087 y (AuxStruct302.smul 1 y') e) : aux_sym_7087 y y' e := fun X hX => by
  have h1 : (AuxStruct302.smul 1 y').Y X = y'.Y X := one_smul _ _
  have := h X hX
  rwa [h1] at this

theorem aux_le_lem_1137 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) : aux_sym_7357.aux_decl_302 sc 5 ≤ 1 / 100 := by
  have hT : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) aux_sym_9897.1
  have h_step_40367 : (100 : ℝ) ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h1 : (100 : ℝ) ^ 243 ≤ sc.T := by
      refine le_trans ?_ aux_sym_9897.1
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((243 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  unfold aux_sym_7357.aux_decl_302
  rw [show -((1 / 3 : ℝ) ^ 5) = -(((243 : ℕ) : ℝ)⁻¹) by norm_num, Real.rpow_neg hT.le, one_div]
  exact inv_anti₀ (by norm_num) h_step_40367

set_option maxHeartbeats 800000 in
theorem log_sqrt_eq_zero_lem : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k)) →
    (∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k) → (∀ α j k, ¬ AuxNs259.expDef_75 η k → h_step_51540 α j k = 0) →
    (∀ α j k, AuxNs259.expDef_28 η β k → h_step_51540 α j k = AuxNs259.aux_sym_165 r α.2 j k) →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_step_38513 ≤ Real.log Q → Real.log Q ≤ US →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' → 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AuxNs3805 sc Q ((h_step_51540 α).aux_sym_3831 h η),
      ∀ J' : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q' ((auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η),
        aux_sym_7087 (auxDef_9483 h Q' R₀ (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
          (AuxStruct302.aux_decl_151 fun x => (J' x).toAuxStruct96.toAuxStruct302) ((C * aux_sym_7357.aux_decl_302 sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) +
            C * aux_sym_7357.aux_decl_302 sc 7 + C / (aux_sym_9400 h * aux_sym_3513 β r)) := by
  obtain ⟨aux_sym_10311, hA⟩ := MeasureZmodNs58.log_sqrt_eq_zero_lem_4
  obtain ⟨aux_sym_519, aux_sym_5273, hB⟩ := MeasureZmodNs103.aux_sym_124
  obtain ⟨cS, hS⟩ := MeasureNnrealNs4.aux_sym_244
  refine ⟨max aux_sym_10311 (max aux_sym_519 cS), max aux_sym_5273 0 + 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_51540 Q Q' _ _ R₀ hN hR hst hle h_step_44527 h_step_52650 h_step_2166 h_step_13523 h_step_46474 h_step_7095
    hq₀ h_step_23486 hR₀ h_step_30549 J J'
  have hRA := hR.mono (le_max_left aux_sym_10311 (max aux_sym_519 cS))
  have h_step_30675 := hR.mono ((le_max_left aux_sym_519 cS).trans (le_max_right aux_sym_10311 (max aux_sym_519 cS)))
  have hRS := hR.mono ((le_max_right aux_sym_519 cS).trans (le_max_right aux_sym_10311 (max aux_sym_519 cS)))
  obtain ⟨h_step_20833, h_step_23726, h_step_25335, h_step_29810, h_step_14040, h_step_7494, h2t, h_step_18935⟩ := hS hN hRS.env hRS.fld_2346 hRS.fld_472
  obtain ⟨aux_sym_2506, h_step_36052⟩ := hA hN hRA hst hle h_step_44527 h_step_46474 h_step_7095 J
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_9897.1
  have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_7095.trans hR.fld_2164
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have h_step_54612 : (0 : ℝ) < Q' := Nat.cast_pos.mpr (NeZero.pos Q')
  have h_step_16207 : (Q' : ℝ) ≤ Q := by
    refine le_trans ?_ h_step_2166
    have h4 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have hr1 : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_637 β r)]
    have h1 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_step_53901 zero_le_one (by linarith)
      linarith
    nlinarith
  have h_step_11388 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_step_54612 h_step_16207
    linarith
  have hnm : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.aux_sym_2731
  have aux_sym_9449 : 0 < Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) := NNReal.coe_pos.mp (aux_sym_4786.trans_le h_step_23726)
  have h_step_22640 : (0 : ℝ) < aux_sym_3513 β r := Nat.cast_pos.mpr (by have := hN.fld_2639; unfold aux_sym_3513; omega)
  have h_step_46942 : 0 ≤ aux_sym_9400 h * aux_sym_3513 β r := mul_nonneg (by unfold aux_sym_9400; linarith [hN.h_pos]) h_step_22640.le
  have aux_sym_2202 : auxDef_4804 auxDef_8627 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [auxDef_8627]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (auxDef_8627 i) : AuxNs269) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [auxDef_8627] <;> norm_num
  have h_step_3829 : ∀ i : Fin 3, aux_sym_7087 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q'
      (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
      (AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹) (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q') (some (auxDef_8627 i)) (2 * r : ℝ≥0)
        (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)))
      ((((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 *
        Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))) :=
    fun i => AuxNs207.aux_sym_7087.smul _ (aux_sym_86.of_zmod_nnreal_lem_5 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (q' := fun _ => Q')
      (some (auxDef_8627 i)) (2 * r : ℝ≥0) h_step_36052)
  have h_step_30410 := AuxNs207.aux_sym_7087.aux_sym_5632 aux_injective_lem_52 aux_sym_2202 (by norm_num : 0 < 3) aux_sym_9449 R₀ h_step_3829
  have h_step_48140 : ∀ (_ : Fin 3) (_ : aux_sym_4585 Φ β r),
      (3 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q := by
    intro _ _
    refine le_trans ?_ h_step_2166
    have aux_sym_4030 : (3 : ℝ) ^ aux_sym_637 β r ≤ 4 ^ aux_sym_637 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((aux_sym_637 β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [aux_sym_4030, hp]
  have h_step_17170 : sc.G ^ 2 ≤ (R₀ : ℝ) / ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr aux_sym_9449), Real.coe_toNNReal _ h_step_46942]
    linarith
  have aux_sym_6491 := aux_sym_86.of_zmod_dist_lem_9 (k := 3) aux_sym_9897 aux_injective_lem_52 le_rfl (by push_cast; linarith) aux_sym_2202
    ⟨fun i => by fin_cases i <;> simp [auxDef_8627] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
    (Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r)) h_step_23726 h_step_25335 R₀ h_step_30549 h_step_29810 (fun i => some (auxDef_8627 i)) hnd
    (fun _ => (aux_sym_3513 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_step_14040) (g := fun _ => MeasureZmodNs58.aux_sym_3884 h η β r h_step_51540)
    (fun _ x => (aux_sym_2506 x).aux_sym_3831) (fun _ x => (aux_sym_2506 x).le_one) hnm (Q := fun _ _ => Q) (fun _ _ => h_step_6634)
    (fun _ => aux_sym_2506) Q' h_step_48140 hq₀ (o := aux_sym_7357.aux_decl_302 sc 5) (aux_le_lem_1137 aux_sym_9897)
    (fun i => MeasureNnrealNs5.aux_lem_6665 (aux_sym_86.of_log_nnreal_lem_12 aux_sym_9897 (some (auxDef_8627 i)) (hnd i) (2 * r : ℝ≥0)
      ((aux_sym_3513 β r : ℝ≥0)⁻¹) h_step_14040 aux_sym_2506 (fun _ => hq₀) (fun _ => h_step_11388) hnm) h_step_17170)
    1 (by rw [NNReal.coe_one]; linarith) (a' := fun x => (auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η)
    (fun x => (J' x).aux_sym_3831) (fun x => (J' x).le_one) J' _ (hB hN h_step_30675 hst hle h_step_44527)
  have hfin := aux_lem_17280 h_step_30410 (aux_lem_23025 aux_sym_6491)
  intro X hX
  refine (hfin X hX).trans ?_
  have h_step_19899 : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (aux_sym_3513 β r : ℝ) = 1 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_mul_cancel₀ h_step_22640.ne'
  have aux_sym_7333 : (0 : ℝ) ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.fld_2681.le (Real.sqrt_nonneg _)
  have hCB : aux_sym_5273 ≤ max aux_sym_5273 0 := le_max_left _ _
  have h_step_42860 : 0 ≤ max aux_sym_5273 0 := le_max_right _ _
  have a0 : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 *
      Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) = aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [← mul_assoc, ← mul_assoc, h_step_19899, one_mul]
  have a1 := mul_le_mul_of_nonneg_right h_step_7494 aux_sym_7333
  have a3 := mul_le_mul_of_nonneg_right hCB (mul_nonneg h_step_18935 aux_sym_7333)
  have aux_sym_6438 := mul_le_mul_of_nonneg_right hCB (mul_nonneg hs aux_sym_7333)
  have aux_sym_6135 := mul_nonneg hs aux_sym_7333
  have aux_sym_1912 := mul_nonneg h_step_42860 (mul_nonneg h_step_18935 aux_sym_7333)
  have a7 : 0 ≤ (max aux_sym_5273 0 + 100) / (aux_sym_9400 h * aux_sym_3513 β r) := div_nonneg (by linarith) h_step_46942
  have a2 := mul_nonneg h_step_18935 aux_sym_7333
  have h_step_34141 := mul_nonneg h_step_42860 (mul_nonneg hs aux_sym_7333)
  have h_step_50190 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 7 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_10581 := mul_nonneg h_step_42860 (h_step_18935.trans h_step_50190)
  rw [a0]
  linarith [a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, h_step_34141, a7, aux_sym_10581, h2t, h_step_50190, h_step_18935]

end MeasureLogNs6

theorem aux_lem_10786 : logSqrtCardDef_4 := by
  obtain ⟨c, C, hC⟩ := MeasureLogNs6.log_sqrt_eq_zero_lem
  refine ⟨c, max C 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_51540 Q Q' _ _ R₀ hN hR hst hle h_step_44527 h_step_3053 h_step_2166 h_step_4604 h_step_46474 h_step_7095
    hq₀ h_step_23486 hR₀ h_step_30549 J J' X hX
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hR.env.aux_sym_4140.1
  have h_step_50190 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 7 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg (by linarith) _
  have h_step_46942 : 0 ≤ aux_sym_9400 h * aux_sym_3513 β r := mul_nonneg (by unfold aux_sym_9400; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  refine (hC hN hR hst hle h_step_44527 h_step_3053 h_step_2166 ((Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (le_max_left _ _)).trans h_step_4604) h_step_46474 h_step_7095 hq₀ h_step_23486 hR₀ h_step_30549 J J' X hX).trans ?_
  have hM : 0 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.fld_2681.le (Real.sqrt_nonneg _)
  have aux_sym_10051 : C ≤ max C 0 := le_max_left _ _
  have h_step_31440 : 0 ≤ max C 0 := le_max_right _ _
  have aux_sym_8407 : C * aux_sym_7357.aux_decl_302 sc 5 ≤ max C 0 * aux_sym_7357.aux_decl_302 sc 7 :=
    (mul_le_mul_of_nonneg_right aux_sym_10051 h_step_18935).trans (mul_le_mul_of_nonneg_left h_step_50190 h_step_31440)
  have aux_sym_6691 : C * η * Real.sqrt (r * Θ) ≤ max C 0 * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right aux_sym_10051 hs
  have aux_sym_5404 : C / (aux_sym_9400 h * aux_sym_3513 β r) ≤ max C 0 / (aux_sym_9400 h * aux_sym_3513 β r) := div_le_div_of_nonneg_right aux_sym_10051 h_step_46942
  have aux_sym_9087 : 0 ≤ max C 0 * aux_sym_7357.aux_decl_302 sc 7 := mul_nonneg h_step_31440 (h_step_18935.trans h_step_50190)
  have aux_sym_7089 := mul_le_mul_of_nonneg_right (add_le_add aux_sym_8407 aux_sym_6691) hM
  have aux_sym_4226 : C * aux_sym_7357.aux_decl_302 sc 7 ≤ max C 0 * aux_sym_7357.aux_decl_302 sc 7 := mul_le_mul_of_nonneg_right aux_sym_10051 (h_step_18935.trans h_step_50190)
  linarith

end aux_sym_10207.AuxNs200
