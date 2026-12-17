module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
import Proofs.Measure.MeasureZmodFilterNeZero
import Proofs.Measure.MeasureFilterExpEq
import Proofs.Measure.MeasurableMeasureZmodEq13
import Proofs.Measure.MeasurableMeasureMatrixEq6
import Proofs.Measure.MeasureZmodFilter40
import Proofs.Measure.MeasureZmodDist39
import Proofs.Measure.MeasureNnreal4
import Proofs.Finset.ExpLogNnrealLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_5153 {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul h_step_23845, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg h_step_23845 _) h1 (one_div_pos.mpr hm).le

theorem aux_le_lem_4002 {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 7) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 2187 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have h1 : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have aux_sym_10106 : (1 / 3 : ℝ) ^ 7 = 1 / 2187 := by norm_num
  rw [neg_le_neg_iff]
  linarith

theorem aux_sym_21 (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g f)) (J' : ∀ l : Fin (r + 1), w.AuxNs3805 sc q' (nnrealFinsetIndicatorDef_3 g f r l)),
      AuxNs207.aux_sym_7087 (zmodNnrealDef r 0 J q' ϖ R)
        (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := AuxNs1394.zmod_dist_ne_zero_lem_5 hTS h_step_8873
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c₁, aux_sym_9197, h_step_29834⟩ := hc₀ ce hce (A + 1)
  refine ⟨C, c₁ + 3000 * (A + 10), ?_⟩
  intro w sc g h_step_5876 h_step_36235 h_step_26254 h_step_50137 h_step_29810 he Θ r hr1 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 h_step_35486 hη ϖ i₀ hi₀ h_step_19059 hϖ f aux_sym_875 hf R h_step_13195
    h_step_42408 q q' _ _ h_step_55426 hlq h_step_39247 J J'
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_49552
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_step_49552
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_step_23845 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have hc1 : c₁ ≤ c₁ + 3000 * (A + 10) := by omega
  have aux_sym_10464 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine aux_le_lem_5153 (m := 1000) h_step_36657 aux_sym_7601 (by norm_num) ?_
    have : ((2 * 1000 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 1000 ≤ c₁ + 3000 * (A + 10) by omega)
    push_cast at this ⊢
    linarith only [this]
  have h_step_8675 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_step_23845.le
  have hu : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := by
    have h := aux_le_lem_5153 (m := 2187) (k := A + 5) h_step_36657 aux_sym_7601 (by norm_num) (by
      have : (((A + 5) * 2187 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
        exact_mod_cast (show (A + 5) * 2187 ≤ c₁ + 3000 * (A + 10) by omega)
      push_cast at this ⊢
      linarith only [this])
    rw [Real.rpow_neg aux_sym_4786.le, ← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos h_step_23845 _) h
  have h_step_1806 : ∀ j ≤ 7, aux_sym_7357.aux_decl_302 sc j ≤ sc.T ^ (-(1 / 2187 : ℝ)) := fun j hj => aux_le_lem_4002 aux_sym_9572 hj
  have hx0 : 0 ≤ (Θ ^ A)⁻¹ := inv_nonneg.2 (pow_nonneg h_step_23845.le _)
  have hx1 : (Θ ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_step_36657)
  have h5 : (Θ ^ 5)⁻¹ ≤ 1 / 10 ^ 10 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
  have hu' : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ / 10 ^ 10 := by
    calc _ ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := hu
      _ ≤ (Θ ^ A)⁻¹ * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h5 hx0
      _ = (Θ ^ A)⁻¹ / 10 ^ 10 := by ring
  have hxA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_step_23845.le, Real.rpow_natCast]
  have h_step_6720 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ (Θ ^ A)⁻¹ / 100 := by
    rw [Real.rpow_neg h_step_23845.le, Real.rpow_natCast, pow_succ, mul_inv]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΘ
    calc (Θ ^ A)⁻¹ * Θ⁻¹ ≤ (Θ ^ A)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left this hx0
      _ = (Θ ^ A)⁻¹ / 100 := by ring
  have hW' := h_step_36235
  obtain ⟨_, aux_sym_4200, h_step_49283, h_step_38957, _, _, _, _⟩ := hW'
  have h_step_45916 : 0 < g.β := g.fld_2271
  have hβ : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_49283
  have h_step_23329 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_49552 aux_sym_4786.le
  have h_step_12443 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_step_45916.le aux_sym_9572
  have h_step_54443 : 10 ≤ g.β * sc.T := by linarith only [h_step_12443, hβ, h_step_23329, h_step_49552]
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by linarith only [h_step_54443]
  have h_step_46761 : g.β * sc.T ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := le_self_pow₀ h_step_17974 (by omega)
  have h_step_2966 : (7 : ℝ) ≤ sc.lo := by linarith only [h_step_38957, h_step_46761, h_step_54443]
  have h_step_47289 : i₀ ≤ g.K := by omega
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_34463 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_47289) g.fld_2681.le)) aux_sym_4200
  have h_step_18296 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_step_45916.le h_step_34010
  have h_step_37717 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_step_34463 h_step_45916.le
  have h_step_3930 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith only [h_step_18296, hβ, h_step_23329, h_step_49552]
  have h_step_27148 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith only [h_step_37717, h_step_46761, h_step_26254, h_step_17974]
  have h_step_2318 : (0 : ℝ) < ϖ := by linarith only [h_step_3930, aux_sym_4786]
  have h_step_47700 : 0 < ϖ := by exact_mod_cast h_step_2318
  have h_step_5519 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ h_step_2318, mul_comm]; exact h_step_13195
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_39069 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_step_49658 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have h_step_25416 : 0 ≤ Real.log q' := Real.log_nonneg h_step_39069
  have h_step_7959 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, h_step_25416]
  have h_step_30448 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, h_step_49658]
  have h_step_8187 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) := by
    calc (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (q : ℝ) := h_step_55426
  have h_step_12471 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have hC : (1 : ℝ) ≤ (C : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast aux_sym_9197)
    have h2 : 10 * sc.T * g.β ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
      have : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := pow_le_pow_right₀ h_step_17974 (by omega)
      have h_step_42554 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_step_54443 (by linarith only [h_step_17974])
      linarith only [h_step_42554, this]
    have h3 : 10 * sc.Y ^ sc.n * sc.T * g.β ≤ q' := by
      rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
      · have a1 := mul_le_mul_of_nonneg_left h2 hY
        have a2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) ≤
            (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg hY (pow_nonneg (by linarith) _)) hC
        linarith only [a1, a2, h_step_39247]
      · linarith only [mul_neg_of_neg_of_pos hY (mul_pos aux_sym_4786 h_step_45916), h_step_39069]
    have h_step_22808 : g.β ≠ 0 := h_step_45916.ne'
    calc 10 * sc.Y ^ sc.n * sc.T = g.β⁻¹ * (10 * sc.Y ^ sc.n * sc.T * g.β) := by
          rw [inv_mul_eq_div, mul_div_assoc, div_self h_step_22808, mul_one]
      _ ≤ g.β⁻¹ * q' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h_step_45916.le)
      _ ≤ sc.τ * q' := mul_le_mul_of_nonneg_right h_step_5876.1.2 (by linarith only [h_step_39069])
  set aux_sym_7098 := sc.T ^ (1 / 1000 : ℝ)
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ aux_sym_7098 := by
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]; push_cast; linarith only [aux_sym_10464, h_step_8675, hΘ, h_step_8765]
  have h_step_20833 : ((3 : ℕ) : ℝ) ≤ aux_sym_7098 := by rw [Nat.cast_ofNat]; linarith only [aux_sym_10464, h_step_8675, hΘ]
  have hc3 : ∀ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) + r + (aux_sym_8906 0 (aux_sym_1160 i) : ℝ) ≤ aux_sym_7098 := by
    intro i; fin_cases i <;> simp [aux_sym_1160, aux_sym_4323, aux_sym_8906] <;> linarith only [aux_sym_10464, h_step_8675, hΘ, h_step_8765]
  have aux_sym_6589 : ∀ (i : Fin 3) (u : ℤ), aux_sym_1160 i = some u → |u| ≤ 2 := by
    intro i u h; fin_cases i <;> simp [aux_sym_1160] at h <;> subst h <;> norm_num
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have aux_sym_2965 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [aux_sym_10464, h_step_8675, hΘ]
    · simp <;> linarith only [aux_sym_10464, h_step_8675, hΘ]
    · simp <;> linarith only [aux_sym_10464, h_step_8675, hΘ]
  have h_step_41159 : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ aux_sym_4939 (by omega)) h_step_29810
  have h_step_1308 := fun i : Fin 3 => aux_sym_10207.AuxNs200.MeasureNnrealNs5.aux_lem_6665
    (aux_sym_86.of_log_nnreal_lem_12 (Q := fun _ : Unit × Fin (r + 1) => q) (Q' := fun _ : Unit × Fin (r + 1) => q')
      (g := fun _ => nnrealFinsetIndicatorDef_6 g f) h_step_50137 (aux_sym_1160 i) (aux_sym_6589 i) (aux_sym_8906 0 (aux_sym_1160 i)) (aux_sym_4323 (aux_sym_1160 i)) (hc3 i)
      (fun _ => J) (fun _ => h_step_12471) (fun _ => hlq) hcard) h_step_5519
  have h_step_49027 : ((10 * r / 3 : ℝ≥0) : ℝ) ≤ aux_sym_7098 := by push_cast; linarith only [aux_sym_10464, h_step_8675, hΘ, h_step_8765]
  have h_step_6791 : aux_sym_7357.aux_decl_302 sc 5 ≤ 1 / 100 := by linarith only [h_step_1806 5 (by norm_num), hu', hx1]
  have h_step_51779 := h_step_29834 w sc g h_step_5876 (aux_sym_9833.AuxNs3631.aux_lem_15531 h_step_36235 hc1)
    ((pow_le_pow_right₀ h_step_17974 hc1).trans h_step_26254) h_step_50137 ((pow_le_pow_right₀ aux_sym_4939 hc1).trans h_step_29810) he Θ r hr1 hrn h_step_8765 hΘ
    ((pow_le_pow_right₀ h_step_36657 hc1).trans aux_sym_7601) h_step_55190 h_step_35486 hη ϖ i₀ hi₀ h_step_19059 hϖ f aux_sym_875 hf
  have h_step_42453 := aux_sym_86.of_zmod_dist_lem_9 (Φ := Unit) (r := r) h_step_50137 aux_sym_11033 (by norm_num) h_step_20833 aux_sym_2202 aux_sym_2965 ϖ h_step_3930 h_step_27148 R
    h_step_42408 h_step_41159 aux_sym_1160 aux_sym_6589 (fun i => aux_sym_4323 (aux_sym_1160 i)) (fun i => aux_sym_8906 0 (aux_sym_1160 i)) hc3
    (g := fun _ _ => nnrealFinsetIndicatorDef_6 g f) (fun _ _ => J.aux_sym_3831) (fun _ _ => J.le_one) hcard (Q := fun _ _ => q)
    (fun _ _ => h_step_7959) (fun _ _ => J) q' (fun _ _ => h_step_8187) h_step_12471 h_step_6791 h_step_1308 (10 * r / 3 : ℝ≥0) h_step_49027
    (a' := fun α => nnrealFinsetIndicatorDef_3 g f r α.2) (fun α => (J' α.2).aux_sym_3831) (fun α => (J' α.2).le_one) (fun α => J' α.2)
    (3⁻¹ * Θ ^ (-((A + 1 : ℕ) : ℝ))) (by
      refine AuxNs26.AuxNs6603.mono sc.ω h_step_51779 (by linarith only [h_step_6720, hx1]) fun P hP h E hE => ?_
      have h7 : 7 ≤ (P : ℕ) := by
        have : (7 : ℝ) ≤ (P : ℕ) := h_step_2966.trans (sc.aux_sym_7862 P hP).1
        exact_mod_cast this
      have hd := h E hE
      rw [AuxNs1394.nnreal_finset_eq_of_zmod_lem_2 g f aux_sym_875 r 0 h_step_47700 P h7 hE, ← AuxNs1394.nnreal_of_zmod_lem_4 (w := w) g f hr1 aux_sym_875 P hE] at hd
      have e1 : ∀ z : (w.core P).W'.M.F, (10 * r : ℝ≥0) • z = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • z) := by
        intro z; rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
      have h_step_16821 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [e1, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_16821] at hd
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 3)
      exact hd.trans (le_of_eq (by ring)))
  intro X hX
  have h1 := AuxNs207.aux_sym_7087.smul 3 h_step_42453 X hX
  have e2 : ((AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302)).Y X) =
      (AuxStruct302.smul 3 (AuxStruct302.smul (10 * r / 3 : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302))).Y X := by
    show (10 * r : ℝ≥0) • _ = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • _)
    rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
  rw [e2]
  refine h1.trans ?_
  have h_step_16821 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [hxA, h_step_16821]
  linarith only [h_step_6720, h_step_1806 7 le_rfl, h_step_1806 5 (by norm_num), hu', hx0]

theorem aux_sym_14 (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.AuxNs3805 sc q' (nnrealFinsetIndicatorDef_2 g U r l)),
      AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_1960 (5 * r : ℝ≥0) (zmodNnrealDef r 0 J q' ϖ R))
        (AuxStruct302.smul (r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-(A : ℝ))) :=
  AuxNs1394.exp_log_le_lem_110 hTS h_step_8873 (aux_sym_21 hTS h_step_8873)

end aux_sym_10207.aux_sym_142
