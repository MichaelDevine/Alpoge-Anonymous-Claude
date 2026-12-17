module
public import Proofs.Measure.MeasureZmodEventuallyEq4
public import Proofs.Measure.MeasureZmodPrimeEq45

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_le_lem_7822 (v : Fin 3) : ∀ u : ℤ, (some (auxDef_8627 v) : AuxNs269) = some u → |u| ≤ 2 := by
  intro u hu
  obtain rfl := Option.some.inj hu
  fin_cases v <;> simp [auxDef_8627]

theorem aux_le_lem_1100 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) : 1 ≤ aux_sym_637 β r := by
  unfold aux_sym_637
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  rw [Nat.ceil_eq_zero] at h0
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have : 0 < 60 * (r : ℝ) / β := div_pos (by linarith) hN.fld_2271
  linarith

theorem aux_le_lem_433 {Φ : Type} [Fintype Φ] [Nonempty Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) :
    (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) ∧
      (aux_sym_637 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by
  have h1 := aux_le_lem_1100 hN
  have hΦ : 1 ≤ Fintype.card Φ := Fintype.card_pos
  have hc : Fintype.card (aux_sym_4585 Φ β r) = Fintype.card Φ * (r + 1) * (aux_sym_637 β r + 1) := by
    simp [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]
  have hc' : Fintype.card (Φ × Fin (r + 1)) = Fintype.card Φ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  constructor
  · rw [hc, hc']
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hn : aux_sym_637 β r + 2 * r ≤ Fintype.card (aux_sym_4585 Φ β r) := by
      rw [hc]
      have : (r + 1) * (aux_sym_637 β r + 1) ≤ Fintype.card Φ * (r + 1) * (aux_sym_637 β r + 1) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hΦ
      nlinarith
    have : ((2 * r : ℝ≥0) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hn

set_option maxHeartbeats 800000 in
theorem sqrt_sum_le_of_log_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [Nonempty Φ] {k₀ : ℤ} {aux_sym_3342 Q : ℕ} [NeZero aux_sym_3342] [NeZero Q] (hN : aux_sym_25 h η β r k₀) (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc)
    (hM : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η))
    (aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((AuxNs3270.nnrealDef_40 h η β r k₀ x).aux_sym_3831 h η)) {δ : ℝ}
    (h_step_42453 : aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506) δ)
    (hQ : 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342) (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q)
    (aux_sym_5417 : Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Fin 3) (X : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)
    (hX : AuxNs2909 X) :
    Real.sqrt (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) -
        aux_sym_7357.aux_decl_302 sc 5 / (aux_sym_3513 β r : ℝ) - δ / (aux_sym_3513 β r : ℝ) ≤
      aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X) := by
  obtain ⟨hnm, hρ⟩ := aux_le_lem_433 (Φ := Φ) hN
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by
    have h_step_42554 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h_step_42554.trans aux_sym_9897.1
  have h_step_48140 : 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ aux_sym_3342 := by
    refine le_trans ?_ hQ
    have aux_sym_4030 : (3 : ℝ) ^ aux_sym_637 β r ≤ 4 ^ aux_sym_637 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((aux_sym_637 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [aux_sym_4030, hp]
  have hl := sqrt_nnreal_le_of_zmod_lem (w := w) (Φ := Φ × Fin (r + 1)) (m := aux_sym_637 β r) (Q := aux_sym_3342) (Q' := Q) aux_sym_9897
    (some (auxDef_8627 v)) (aux_le_lem_7822 v) (2 * r : ℝ≥0) (hρ.trans hM) aux_sym_2506 h_step_48140 hQ' aux_sym_5417 hM X hX
  have hsum : (∑ α : aux_sym_4585 Φ β r, ((((aux_sym_637 β r - (α.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 *
      integralNnrealFinsetDef sc.n ((AuxNs3270.nnrealDef_40 h η β r k₀ α).aux_sym_3831 h η) ((AuxNs3270.nnrealDef_40 h η β r k₀ α).aux_sym_3831 h η)) =
      (aux_sym_3513 β r : ℝ) ^ 2 * ∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
        ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← eq_of_nnreal_lem_115, ← AuxNs3270.of_nnreal_lem_3, AuxNs3270.nnreal_lem_41 hN x, AuxNs3270.of_nnreal_lem_3, eq_of_nnreal_lem_115]
    simp
  rw [hsum] at hl
  have h_step_22640 : (0 : ℝ) < aux_sym_3513 β r := by
    have := aux_le_lem_1100 hN
    unfold aux_sym_3513
    exact_mod_cast (by omega : 0 < aux_sym_637 β r + 2 * r)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_step_22640.le] at hl
  have hE := aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0) h_step_42453 X hX
  have h_step_35581 := dist_triangle ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
      (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)).Y X)
    ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
      (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))).Y X) 0
  rw [dist_comm] at hE
  have h_step_3829 : aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X) =
      (aux_sym_3513 β r : ℝ)⁻¹ * aux_sym_2804 ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
        (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))).Y X) := by
    change aux_sym_2804 (((aux_sym_3513 β r : ℝ≥0))⁻¹ • _) = _
    rw [aux_eq_lem_14871]
    simp
  rw [h_step_3829]
  unfold aux_sym_2804 at hl ⊢
  rw [div_eq_inv_mul, div_eq_inv_mul]
  have hinv : 0 < (aux_sym_3513 β r : ℝ)⁻¹ := inv_pos.2 h_step_22640
  have key : (aux_sym_3513 β r : ℝ) * Real.sqrt (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
      ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) - aux_sym_7357.aux_decl_302 sc 5 - δ ≤
      dist ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
        (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))).Y X) 0 := by linarith
  have := mul_le_mul_of_nonneg_left key hinv.le
  rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ h_step_22640.ne', one_mul] at this
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795
