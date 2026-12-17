module
public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureZmodEventuallyEq4
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureDistNs28

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs1422

theorem sqrt_nnreal_exists_lem : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q : ℕ} [NeZero aux_sym_3342] [NeZero Q],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q →
    ∀ (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (Φ := Φ) (β := β) (r := r) h η k₀ x).aux_sym_3831 h η))
      (aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)
          ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) →
      ∀ i : Fin 3, AuxNs5581 (aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 i)) Q
        (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (sc.G ^ 2) (2 * aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q _ _ hN hR hS J aux_sym_2506 h_step_42453 i
  have hT := hR.env.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hβ := hN.fld_2271
  have h_step_3022 := hN.fld_1526
  have h_step_8222 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_28049 : 1200 * (r : ℝ) ≤ aux_sym_637 β r := by
    have hc : 60 * (r : ℝ) / β ≤ aux_sym_637 β r := Nat.le_ceil _
    have h1 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have h_step_4685 : (1 : ℝ) ≤ aux_sym_3513 β r := by
    unfold aux_sym_3513
    push_cast
    linarith
  have h_step_23845 : (aux_sym_637 β r : ℝ) ≤ Θ := hR.fld_2346
  have aux_sym_7601 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h_step_51948 : 0 ≤ Θ := le_trans h_step_8222 h_step_23845
    have h1 : Θ ^ 2000 ≤ sc.T := hR.env.fld_1300
    calc Θ = (Θ ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h_step_51948 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h_step_51948 _) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have h_step_49251 : (3 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : (3 : ℝ) ^ 2000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 2000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (3 : ℝ) ^ 2000 ≤ sc.T := le_trans h0 hT.1
    calc (3 : ℝ) = ((3 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have aux_sym_4074 : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hρ : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (aux_sym_637 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hinv : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ h_step_4685
    have h_step_27763 : ((2 * r : ℝ≥0) : ℝ) = 2 * r := by push_cast; ring
    rw [h_step_27763, aux_sym_4074]
    have hss := mul_le_mul_of_nonneg_right h_step_49251 (le_trans (by norm_num) h_step_49251)
    linarith
  have aux_sym_6589 : ∀ u : ℤ, some (auxDef_8627 i) = some u → |u| ≤ 2 := by
    intro u hu
    cases hu
    fin_cases i <;> simp [auxDef_8627]
  have hQ' : ∀ _α : aux_sym_4585 Φ β r, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (Q : ℝ) := by
    intro _
    have h1 := hS.2.2.2.2
    have h_step_55097 : 0 ≤ sc.τ * (Q : ℝ) := mul_nonneg sc.aux_sym_3445.le (Nat.cast_nonneg _)
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_step_23329 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left     h_step_23329 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy)
      linarith
    · nlinarith
  have h_step_18664 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_step_12739 : (Q : ℝ) ≤ aux_sym_3342 := by
    have a1 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have hk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_trans (le_mul_of_one_le_left h_step_18664.le hk) hS.1
  have aux_sym_5417 : ∀ _α : aux_sym_4585 Φ β r, Real.log aux_sym_3342 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    linarith [hS.2.2.2.1, Real.log_le_log h_step_18664 h_step_12739]
  have hnm : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hR.card_le (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have hE := aux_sym_86.of_log_nnreal_lem_12 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (Q := fun _ => aux_sym_3342) (Q' := fun _ => Q) hT
    (some (auxDef_8627 i)) aux_sym_6589 (2 * r : ℝ≥0) ((aux_sym_3513 β r : ℝ≥0)⁻¹) hρ aux_sym_2506 hQ' aux_sym_5417 hnm
  have hn1 := aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0) h_step_42453
  have hn2 := AuxNs207.aux_sym_7087.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹) hn1
  have h_step_13124 : Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) ≤ sc.T ^ (1 / 200000 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hR.card_le
    rw [Real.sqrt_eq_rpow (sc.T ^ (1 / 100000 : ℝ)), ← Real.rpow_mul aux_sym_4786] at h1
    calc Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) ≤ sc.T ^ ((1 / 100000 : ℝ) * (1 / 2)) := h1
      _ = sc.T ^ (1 / 200000 : ℝ) := by norm_num
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))
        ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left h_step_13124 (Real.rpow_nonneg aux_sym_4786 _)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 200000) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_36715 : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 *
      Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) = aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  intro X hX
  obtain ⟨u, hu, hdu⟩ := hE X hX
  refine ⟨u, hu, ?_⟩
  have hd := hn2 X hX
  rw [h_step_36715] at hd
  calc dist u ((aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X)
      ≤ dist u ((AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹) (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0)
          (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506))).Y X) +
        dist ((AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹) (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0)
          (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506))).Y X)
          ((aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X) :=
        dist_triangle _ _ _
    _ ≤ aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 5 := by
        rw [dist_comm] at hd
        exact add_le_add hdu (le_trans hd h_step_1806)
    _ = 2 * aux_sym_7357.aux_decl_302 sc 5 := by ring

end aux_sym_10207.AuxNs200.MeasureDistNs28
