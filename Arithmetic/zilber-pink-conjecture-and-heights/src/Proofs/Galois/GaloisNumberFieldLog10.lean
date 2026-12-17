module
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty6
public import Proofs.General.ExpLogSqrtLe19
public import Proofs.General.SqrtLe12
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def auxDef_7095 (Y : ℕ) (S : ℝ) : ℕ := ⌊w.aux_sym_10653 Y * S⁻¹ ^ 200⌋₊

def cardDef_94 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * AuxNs4950.aux_decl_515 P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

def logDef_17 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * aux_sym_406 (w.cardDef_94 S P n Y N') (2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N') + 2)

def cardDef_33 (Y : ℕ) (S : ℝ) : ℝ :=
  (Fintype.card w.D : ℝ) * w.aux_sym_9065 * S⁻¹ ^ 300 * w.aux_sym_10653 Y / w.auxDef_7095 Y S

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_54 {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ^ 10 ≤ S)
    (hc1 : 100 ≤ w.aux_sym_9065) (aux_sym_1538 : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (h_step_43370 : Y < P)
    (h_step_20485 : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N')) + 1 ≤ S) ∧
    (1 ≤ w.auxDef_7095 Y S ∧ k ≤ w.auxDef_7095 Y S ∧ 2 * w.auxDef_7095 Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S ≤ w.aux_sym_10653 Y ∧ (2 * w.aux_sym_9065 ^ 3 * w.auxDef_7095 Y S) ^ Fintype.card w.D < P ∧ 2 * w.aux_sym_9065 * w.aux_sym_10653 Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ AuxNs4950.aux_decl_515 P n N' ∧ AuxNs4950.aux_decl_515 P n N' ≤ 1 / 8 ∧
      AuxNs4950.aux_decl_515 P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.cardDef_94 S P n Y N' ∧ w.cardDef_94 S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.logDef_17 S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (AuxNs4950.aux_decl_786 S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.logDef_17 S P n Y N' + AuxNs4950.aux_decl_880 S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.cardDef_33 Y S ∧ w.cardDef_33 Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.cardDef_33 Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.auxDef_7095 Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.auxDef_7095 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have aux_sym_2954 : w.auxDef_7095 Y S = ⌊w.aux_sym_10653 Y * S⁻¹ ^ 200⌋₊ := rfl
  have h_step_19898 : w.cardDef_94 S P n Y N' = 4 * AuxNs4950.aux_decl_515 P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.logDef_17 S P n Y N' = 2 * Real.sqrt (3 * w.cardDef_94 S P n Y N' ^ ((3 : ℝ) / 4) +
      w.cardDef_94 S P n Y N' * (2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N') + 2)) := rfl
  have h_step_6212 : w.cardDef_33 Y S = (Fintype.card w.D : ℝ) * w.aux_sym_9065 * S⁻¹ ^ 300 * w.aux_sym_10653 Y / w.auxDef_7095 Y S := rfl
  have aux_sym_8077 : w.aux_sym_1597 Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have aux_sym_5656 : w.aux_sym_10653 Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold AuxNs1686.aux_sym_10653; rw [one_div]
  generalize w.logDef_17 S P n Y N' = η at *
  generalize w.cardDef_33 Y S = ζ at *
  generalize w.cardDef_94 S P n Y N' = τ at *
  generalize w.auxDef_7095 Y S = H at *
  generalize w.aux_sym_1597 Y N' = M at *
  generalize w.aux_sym_10653 Y = r at *
  generalize w.aux_sym_9065 = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have aux_sym_6653 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_55943 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have aux_sym_10652 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have aux_sym_6640 : (1 : ℝ) ≤ k := by linarith
  have aux_sym_799 : 1 ≤ t := by linarith
  have h_step_13465 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le aux_sym_6640 aux_sym_799
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ h_step_13465 (by omega)).trans hY
  have h_step_36904 : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hSd
  have h_step_36990 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    h_step_20485.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have h_step_40752 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ h_step_13465) hY'
  have aux_sym_1386 : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have h_step_46413 : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg aux_sym_1386
  have h_step_12648 : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left h_step_46413 aux_sym_6653) hlq
  obtain ⟨⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922, -⟩, -, ⟨h_step_39118, h_step_44486, -, h_step_33600⟩, ⟨h_step_7267, h_step_332, h_step_44834, h_step_34684, h_step_2606, -, -⟩,
    ⟨h_step_19307, -, h_step_3151, h_step_16675⟩, -, -⟩ := AuxNs4950.log_sqrt_le_lem_50 hS ht' hk' hY' h_step_43370 h_step_36990 hq h_step_12648
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at h_step_36904 h_step_36990 h_step_2606 h_step_19307 h_step_3151 h_step_16675 aux_sym_2954 h_step_19898 h_step_6212 ⊢
  have h_step_13458 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, h_step_13458, one_pow, one_mul]
  have h_step_7726 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have aux_sym_10764 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have h_step_46587 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have aux_sym_4595 : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have h_step_13127 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have h_step_17771 : (d : ℝ) ≤ S := hd.trans h_step_13127
  obtain ⟨⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_4226, aux_sym_7089⟩, h_step_6656, h_step_6652, h_step_36076, hr0, h_step_52708⟩ :=
    SqrtNs3.aux_decl_373 hS hu hc hc1 aux_sym_1538 ht hk hY h_step_43370 aux_sym_5656 aux_sym_2954
  have h_step_33655 : (0 : ℝ) < Y := by linarith
  have h_step_22606 : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have h_step_19648 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, h_step_22606, mul_one]
  have h_step_43011 := mul_le_mul_of_nonneg_right h_step_6652 (pow_nonneg hu0.le 800)
  have h_step_28053 : (Y : ℝ) < P := by exact_mod_cast h_step_43370
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [h_step_46587 300]) h_step_33655.le
    linarith
  have h_step_10908 : (1 : ℝ) ≤ 2 * Y := by linarith
  have aux_sym_2439 : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq; rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' h_step_33655
  have h_step_6145 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ h_step_40752 (show 5 ≠ 0 by norm_num); linarith
  have h_step_504 : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have h_step_37404 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ h_step_10908
  have h_step_43576 : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have aux_sym_6804 : (0 : ℝ) < N' := by
    have := le_trans (le_mul_of_one_le_left (by positivity) h_step_37404) hN; linarith
  have h_step_21911 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right h_step_52708 (pow_nonneg hu0.le 1000)
    linarith
  have h_step_7296 : AuxNs4950.aux_decl_515 P n N' ≤ u ^ 1000 := by
    unfold AuxNs4950.aux_decl_515
    rw [div_le_iff₀ aux_sym_6804]
    have e2 := mul_le_mul h_step_6145 h_step_43576 (by positivity) (by positivity)
    have aux_sym_7858 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) h_step_21911
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have aux_sym_2947 : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ aux_sym_2439]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul h_step_43576 (by linarith) (by positivity) (by positivity)
    have aux_sym_755 := mul_le_mul_of_nonneg_left h_step_21911 aux_sym_6804.le
    linarith
  have h_step_35219 : Y * M ≤ (Y * N') ^ d := by rw [aux_sym_8077]; exact Nat.mul_div_le _ _
  have h_step_14570 : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    have hc' : (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d := by exact_mod_cast h_step_35219
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos hc'
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨h_step_31128, h_step_53848, hη⟩ := SqrtNs3.le_of_sqrt_lem_6 hS hu hc hc1 hd h_step_44834 h_step_7296 (by positivity) aux_sym_2947 h_step_14570 h_step_19898 eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht'
  have h_step_38735 : AuxNs4950.aux_decl_880 S k ≤ 20 * u ^ 298 := by
    unfold AuxNs4950.aux_decl_880
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have aux_sym_4691 : 0 ≤ ζ := by
    rw [h_step_6212]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
      (pow_nonneg hu0.le _)) hr0) (Nat.cast_nonneg _)
  have hζ : ζ ≤ u ^ 30 := by
    rw [h_step_6212, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; exact mul_le_mul h_step_17771 h_step_13127 hc0 hS0.le
    have h_step_51337 : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      have e : S ^ 2 * u ^ 100 = u ^ 98 := key 2 98
      linarith
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul h_step_51337 h_step_36076 (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have aux_sym_7858 := aux_sym_10764 31 98 (by norm_num)
    have aux_sym_755 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := aux_sym_4595 30 1
    have aux_sym_6595 : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30; linarith) (by linarith)
    rw [e1]; linarith
  have aux_sym_9068 : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have aux_sym_7858 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
    linarith
  have h_step_10082 : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := aux_sym_10764 31 300 (by norm_num)
      have e2 := aux_sym_10764 31 800 (by norm_num)
      have aux_sym_7858 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := aux_sym_4595 30 1
      have aux_sym_755 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have aux_sym_7858 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := aux_sym_4595 16 10
    have aux_sym_755 := pow_pos hu0 16
    have aux_sym_6595 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [aux_sym_6595]
    linarith
  have h_step_37835 : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have h_step_3248 : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have aux_sym_7858 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
      have aux_sym_755 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ aux_sym_6640 (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right h_step_3248 (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := aux_sym_10764 10 798 (by norm_num)
    have aux_sym_7858 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := aux_sym_4595 8 2
    have aux_sym_755 := pow_pos hu0 8
    linarith
  refine ⟨⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922, ?_⟩, ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_4226, aux_sym_7089, h_step_36904⟩, ⟨h_step_39118, h_step_44486, h_step_33600⟩,
    ⟨h_step_7267, h_step_332, h_step_44834, h_step_34684, h_step_2606, h_step_31128, h_step_53848, ?_⟩, ⟨h_step_19307, ?_, h_step_3151, h_step_16675⟩, ⟨aux_sym_4691, hζ⟩, h_step_10082, h_step_37835⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := aux_sym_4595 70 3; have := pow_pos hu0 70
    linarith
  · have e1 := aux_sym_10764 61 73 (by norm_num)
    have e2 := aux_sym_10764 61 298 (by norm_num)
    have aux_sym_7858 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := aux_sym_4595 60 1
    have aux_sym_6595 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have aux_sym_8197 := pow_pos hu0 60
    rw [aux_sym_6595]
    linarith

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
