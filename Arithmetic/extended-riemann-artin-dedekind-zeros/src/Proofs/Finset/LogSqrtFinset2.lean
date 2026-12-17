module
public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.AuxNs569

open aux_sym_9833 aux_sym_10207

def aux_sym_10904 (C₀ : ℝ) : ℕ := 4 * ⌈C₀⌉₊ + 20

def auxDef_3527 (C₀ aux_sym_10149 : ℝ) : ℝ := |aux_sym_10149| + 4 * C₀ + 19

def sqrtDef (C₀ C : ℝ) : ℝ := Real.sqrt (2 * C₀ + 10) + 2 * C

def auxDef_13103 (C₀ C ϑ B : ℝ) : ℝ := 10 * (sqrtDef C₀ C + C + 1) * (|B| / ϑ + 1)

def auxDef_13041 (C₀ C aux_sym_10149 : ℝ) : ℝ := C * auxDef_3527 C₀ aux_sym_10149 + 1 + sqrtDef C₀ C ^ 2

def auxDef_12214 (C₀ : ℝ) (K : ℕ) : ℕ := 100 * (2 * K + aux_sym_10904 C₀ + 5)

def auxDef_3037 (C₀ C ϑ B : ℝ) : ℝ := max 3 (max (2 * C) (4 * auxDef_13103 C₀ C ϑ B ^ 2))

def auxDef_6103 (C₀ C aux_sym_10149 ϑ B : ℝ) : ℝ :=
  max (10 ^ 9) (max ((C + 1) ^ (40 / 7 : ℝ)) (max (auxDef_3037 C₀ C ϑ B ^ (1 / ϑ)) (4 * C * auxDef_3527 C₀ aux_sym_10149 * 10 ^ 9)))

theorem aux_le_lem_1447 (C₀ : ℝ) (K : ℕ) : 2500 ≤ auxDef_12214 C₀ K ∧ 2 * K + 2 + aux_sym_10904 C₀ ≤ auxDef_12214 C₀ K := by
  unfold auxDef_12214 aux_sym_10904; constructor <;> omega

theorem aux_lt_lem_869 {C₀ C aux_sym_10149 : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : 0 < auxDef_13041 C₀ C aux_sym_10149 := by
  have h3 : 0 < auxDef_3527 C₀ aux_sym_10149 := by unfold auxDef_3527; have := abs_nonneg aux_sym_10149; linarith
  have := mul_pos hC h3
  unfold auxDef_13041; nlinarith [sq_nonneg (sqrtDef C₀ C)]

structure AuxNs2514 (C₀ C aux_sym_10149 ϑ B : ℝ) (K ce : ℕ) (x : ℝ) (sc : AuxStruct286) (h ε Θ : ℝ) (n κ aux_sym_7106 N : ℕ) : Prop where
  hC₀ : 0 < C₀
  hC : 0 < C
  aux_sym_4395 : 0 < ϑ
  aux_sym_3111 : 10 ^ 9 ≤ x
  hxC : C + 1 ≤ x ^ (7 / 40 : ℝ)
  hxK : 4 * C * auxDef_3527 C₀ aux_sym_10149 * 10 ^ 9 ≤ x
  hn3 : 3 ≤ (n : ℝ)
  aux_sym_10309 : 2 * C ≤ n
  aux_sym_6924 : 4 * auxDef_13103 C₀ C ϑ B ^ 2 ≤ n
  hS : AuxNs4777.LogStruct9 ce (auxDef_12214 C₀ K) B x sc h
  hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8))
  hκ : κ = ⌈ε⁻¹ ^ 2⌉₊
  hxn : x ^ ϑ ≤ n
  hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  aux_sym_8098 : x ≤ Θ
  aux_sym_7601 : Θ ^ auxDef_12214 C₀ K ≤ sc.T
  aux_sym_3331 : Real.log aux_sym_7106 ≤ aux_sym_10149 * n * Real.log n
  hN1 : 1 ≤ N
  hN2 : Θ ^ (2 * K) ≤ N
  aux_sym_4271 : (N : ℝ) ≤ Θ ^ (2 * K + 1)

theorem aux_lem_21166 {C₀ C aux_sym_10149 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : AuxStruct286} {h ε Θ : ℝ} {n κ aux_sym_7106 N : ℕ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (aux_sym_4395 : 0 < ϑ) (hx : auxDef_6103 C₀ C aux_sym_10149 ϑ B ≤ x)
    (hS : AuxNs4777.LogStruct9 ce (auxDef_12214 C₀ K) B x sc h) (hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8)))
    (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hxn : x ^ ϑ ≤ n) (hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)) (aux_sym_8098 : x ≤ Θ)
    (aux_sym_7601 : Θ ^ auxDef_12214 C₀ K ≤ sc.T) (aux_sym_3331 : Real.log aux_sym_7106 ≤ aux_sym_10149 * n * Real.log n) (hN1 : 1 ≤ N)
    (hN2 : Θ ^ (2 * K) ≤ N) (aux_sym_4271 : (N : ℝ) ≤ Θ ^ (2 * K + 1)) :
    AuxNs2514 C₀ C aux_sym_10149 ϑ B K ce x sc h ε Θ n κ aux_sym_7106 N := by
  have h_step_256 : (10 : ℝ) ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C + 1) ^ (40 / 7 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : auxDef_3037 C₀ C ϑ B ^ (1 / ϑ) ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h_step_28230 : 4 * C * auxDef_3527 C₀ aux_sym_10149 * 10 ^ 9 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h_step_54573 : 0 ≤ auxDef_3037 C₀ C ϑ B := le_trans (by norm_num) (le_max_left _ _)
  have h_step_25576 : auxDef_3037 C₀ C ϑ B ≤ n := by
    have h1 : (auxDef_3037 C₀ C ϑ B ^ (1 / ϑ)) ^ ϑ ≤ x ^ ϑ :=
      Real.rpow_le_rpow (Real.rpow_nonneg h_step_54573 _) hx3 aux_sym_4395.le
    rw [← Real.rpow_mul h_step_54573, one_div, inv_mul_cancel₀ aux_sym_4395.ne', Real.rpow_one] at h1
    exact h1.trans hxn
  have aux_sym_9197 : 0 ≤ C + 1 := by linarith
  have hxC : C + 1 ≤ x ^ (7 / 40 : ℝ) := by
    have h1 : ((C + 1) ^ (40 / 7 : ℝ)) ^ (7 / 40 : ℝ) ≤ x ^ (7 / 40 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg aux_sym_9197 _) hx2 (by norm_num)
    rwa [← Real.rpow_mul aux_sym_9197, show (40 / 7 : ℝ) * (7 / 40) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hC₀, hC, aux_sym_4395, h_step_256, hxC, h_step_28230, le_trans (le_max_left _ _) h_step_25576,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_step_25576,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_step_25576, hS, hε, hκ, hxn, hnx, aux_sym_8098, aux_sym_7601,
    aux_sym_3331, hN1, hN2, aux_sym_4271⟩

namespace AuxNs2514

variable {C₀ C aux_sym_10149 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : AuxStruct286} {h ε Θ : ℝ} {n κ aux_sym_7106 N : ℕ}
  (H : AuxNs2514 C₀ C aux_sym_10149 ϑ B K ce x sc h ε Θ n κ aux_sym_7106 N)
include H

theorem aux_le_lem_8021 : 1 ≤ x := le_trans (by norm_num) H.aux_sym_3111

theorem aux_le_lem_3821 : x ≤ sc.T :=
  (le_self_pow₀ H.aux_le_lem_8021 (by have := (aux_le_lem_1447 C₀ K).1; omega)).trans H.hS.aux_sym_5686

theorem aux_le_lem_7893 : 10 ^ 9 ≤ sc.T := H.aux_sym_3111.trans H.aux_le_lem_3821

theorem aux_le_lem_5472 : 1 ≤ sc.T := le_trans (by norm_num) H.aux_le_lem_7893

theorem aux_le_lem_3351 : 1 ≤ Θ := H.aux_le_lem_8021.trans H.aux_sym_8098

theorem aux_le_lem_4314 : 1 ≤ h := (one_le_pow₀ H.aux_le_lem_5472).trans H.hS.fld_2143

theorem aux_sym_974 : (0 : ℝ) < n := by linarith [H.hn3]

theorem aux_sym_1418 : (1 : ℝ) ≤ n := by linarith [H.hn3]

theorem aux_le_lem_7180 : (n : ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le H.aux_le_lem_8021 (show (0.95 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at this
  exact H.hnx.trans this

theorem log_le_lem_696 : 1 ≤ Real.log n := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, H.hn3])

theorem log_le_lem_518 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos H.aux_sym_974]

theorem aux_le_lem_7922 : (1 : ℝ) ≤ N := by exact_mod_cast H.hN1

theorem aux_sym_4207 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := Real.rpow_nonneg (by linarith [H.aux_le_lem_5472]) _

theorem aux_le_lem_9782 : aux_sym_7357.aux_decl_302 sc 9 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.aux_le_lem_5472 (by norm_num)

theorem aux_sym_4668 : Real.log sc.T ≤ |B| / ϑ * Real.log n := by
  have hS := H.hS
  have hT := H.aux_le_lem_5472
  have aux_sym_8036 : sc.ω.S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty sc.ω.S with he | aux_sym_8036
    · have h1 := sc.ω.aux_sym_7409
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
    · exact aux_sym_8036
  obtain ⟨P, hP⟩ := aux_sym_8036
  have h_step_40926 : sc.lo ≤ sc.Y := (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2
  have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le H.aux_le_lem_4314 hT
  have h2 : Real.log ((h * sc.T) ^ auxDef_12214 C₀ K) ≤ Real.log sc.Y :=
    Real.log_le_log (by positivity) (hS.aux_sym_4805.trans h_step_40926)
  rw [Real.log_pow] at h2
  have h3 : Real.log sc.T ≤ Real.log (h * sc.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) H.aux_le_lem_4314)
  have hc : (1 : ℝ) ≤ auxDef_12214 C₀ K := by
    have := (aux_le_lem_1447 C₀ K).1
    exact_mod_cast (show 1 ≤ auxDef_12214 C₀ K by omega)
  have h_step_54981 : Real.log (h * sc.T) ≤ auxDef_12214 C₀ K * Real.log (h * sc.T) :=
    le_mul_of_one_le_left (Real.log_nonneg h_step_36435) hc
  have h4 : Real.log sc.T ≤ B * Real.log x := by linarith [hS.log_fld_51]
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg H.aux_le_lem_8021
  have h5 : ϑ * Real.log x ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.aux_le_lem_8021]) ϑ) H.hxn
    rwa [Real.log_rpow (by linarith [H.aux_le_lem_8021])] at this
  have aux_sym_10106 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0
  have aux_sym_4395 := H.aux_sym_4395
  have h7 : |B| * Real.log x ≤ |B| / ϑ * Real.log n :=
    calc |B| * Real.log x = |B| / ϑ * (ϑ * Real.log x) := by field_simp
      _ ≤ |B| / ϑ * Real.log n := mul_le_mul_of_nonneg_left h5 (div_nonneg (abs_nonneg B) aux_sym_4395.le)
  linarith

theorem aux_lt_lem : 0 < ε := by rw [H.hε]; exact Real.rpow_pos_of_pos H.aux_sym_974 _

theorem aux_le_lem_5225 : ε ≤ 1 := by
  rw [H.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos H.aux_sym_1418 (by linarith [H.hC₀])

theorem aux_le_lem_10365 : 1 ≤ ε⁻¹ := (one_le_inv₀ H.aux_lt_lem).mpr H.aux_le_lem_5225

theorem aux_lt_lem_204 : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos H.aux_sym_974 _

theorem aux_le_lem_5555 : (n : ℝ) ^ (-C₀) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.aux_sym_1418 (by linarith [H.hC₀])

theorem aux_le_lem_387 : ((n : ℝ) ^ (-C₀))⁻¹ ≤ (n : ℝ) ^ ⌈C₀⌉₊ := by
  rw [Real.rpow_neg H.aux_sym_974.le, inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le H.aux_sym_1418 (Nat.le_ceil C₀)

theorem aux_eq_lem_1858 : ε = ((n : ℝ) ^ (-C₀) / (n : ℝ) ^ 4) ^ 2 := by
  have hn := H.aux_sym_974
  have e1 : ((n : ℝ) ^ (-C₀)) ^ 2 = (n : ℝ) ^ (-C₀ * 2) := by
    rw [Real.rpow_mul hn.le, Real.rpow_two]
  have e2 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [H.hε, div_pow, e1, e2, ← Real.rpow_sub hn]
  congr 1; ring

theorem log_eq_lem_63 : Real.log ε⁻¹ = (2 * C₀ + 8) * Real.log n := by
  rw [Real.log_inv, H.hε, Real.log_rpow H.aux_sym_974]; ring

theorem aux_le_lem_1797 : ε⁻¹ ^ 2 ≤ κ := by rw [H.hκ]; exact Nat.le_ceil _

theorem aux_le_lem_10672 : (1 : ℝ) ≤ κ := (one_le_pow₀ H.aux_le_lem_10365).trans H.aux_le_lem_1797

theorem aux_le_lem_8097 : (κ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by
  have h1 : (κ : ℝ) < ε⁻¹ ^ 2 + 1 := by
    rw [H.hκ]; exact Nat.ceil_lt_add_one (by have := H.aux_le_lem_10365; positivity)
  have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ H.aux_le_lem_10365
  linarith

theorem aux_le_lem_1787 : ε⁻¹ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ aux_sym_10904 C₀ := by
  have hr := H.aux_lt_lem_204
  have aux_sym_1930 : (n : ℝ) ≠ 0 := H.aux_sym_974.ne'
  have e : ∀ ρ : ℝ, ρ ≠ 0 → (((ρ / (n : ℝ) ^ 4) ^ 2)⁻¹) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ρ⁻¹ ^ 4 := by
    intro ρ hρ; field_simp
  have hri : 0 ≤ ((n : ℝ) ^ (-C₀))⁻¹ := inv_nonneg.mpr hr.le
  calc ε⁻¹ ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ((n : ℝ) ^ (-C₀))⁻¹ ^ 4 := by rw [H.aux_eq_lem_1858, e _ hr.ne']
    _ ≤ (n : ℝ) ^ 20 * ((n : ℝ) ^ ⌈C₀⌉₊) ^ 4 := by
      gcongr
      exact H.aux_le_lem_387
    _ = (n : ℝ) ^ aux_sym_10904 C₀ := by rw [aux_sym_10904, ← pow_mul]; ring

theorem log_le_lem_444 : Real.log ((κ : ℝ) * n) ≤ (4 * C₀ + 18) * Real.log n := by
  have aux_sym_6640 := H.aux_le_lem_10672
  have he0 : ε⁻¹ ≠ 0 := inv_ne_zero H.aux_lt_lem.ne'
  have h1 : Real.log ((κ : ℝ) * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
    Real.log_le_log (mul_pos (by linarith) H.aux_sym_974) (mul_le_mul_of_nonneg_right H.aux_le_lem_8097 H.aux_sym_974.le)
  have e1 : Real.log (2 * ε⁻¹ ^ 2 * n) = Real.log 2 + 2 * Real.log ε⁻¹ + Real.log n := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 2 he0)) H.aux_sym_974.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 he0), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith [H.hn3])
  rw [e1, H.log_eq_lem_63] at h1
  nlinarith

theorem log_le_lem_845 : Real.log aux_sym_7106 + n + Real.log ((κ : ℝ) * n) ≤ auxDef_3527 C₀ aux_sym_10149 * n * Real.log n := by
  have h1 := H.log_le_lem_444
  have hl := H.log_le_lem_696
  have hn := H.aux_sym_1418
  have aux_sym_3331 : Real.log aux_sym_7106 ≤ |aux_sym_10149| * n * Real.log n :=
    H.aux_sym_3331.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_10149) H.aux_sym_974.le)
      (by linarith))
  have a1 : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have a2 : Real.log n ≤ n * Real.log n := by nlinarith
  have a3 : (4 * C₀ + 18) * Real.log n ≤ (4 * C₀ + 18) * (n * Real.log n) :=
    mul_le_mul_of_nonneg_left a2 (by linarith [H.hC₀])
  have e : auxDef_3527 C₀ aux_sym_10149 * n * Real.log n =
      |aux_sym_10149| * n * Real.log n + n * Real.log n + (4 * C₀ + 18) * (n * Real.log n) := by
    unfold auxDef_3527; ring
  rw [e]; linarith

end AuxNs2514

end aux_sym_10207.Base.AuxNs569
