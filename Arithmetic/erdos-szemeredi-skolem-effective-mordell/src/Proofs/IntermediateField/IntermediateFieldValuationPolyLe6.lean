module
public import Proofs.IntermediateField.IntermediateFieldValuationPoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

namespace AuxNs3285

theorem aux_sym_10893 {K : Type*} [Ring K] (u : Valuation K ℝ≥0) (n : ℕ) : u (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (u.map_add _ _).trans (max_le ih (by simp))

theorem le_of_nnreal_lem_110 (s : aux_sym_3292) (w : ℝ≥0) (hw : w ≤ 1) (hwp : w ^ (s.p - 1) = s.v (s.p : aux_sym_7787)) {i : ℕ}
    (hi : i ≠ 0) : s.v ((s.p.choose i : ℕ) : aux_sym_7787) ≤ w ^ (s.p - i) := by
  rcases lt_trichotomy i s.p with h | rfl | h
  · obtain ⟨m, hm⟩ := s.prime.dvd_choose_self hi h
    rw [hm, Nat.cast_mul, map_mul]
    calc s.v (s.p : aux_sym_7787) * s.v (m : aux_sym_7787) ≤ s.v (s.p : aux_sym_7787) * 1 :=
          mul_le_mul_of_nonneg_left (aux_sym_10893 _ m) zero_le
      _ = w ^ (s.p - 1) := by rw [mul_one, hwp]
      _ ≤ w ^ (s.p - i) := pow_le_pow_of_le_one zero_le hw (by omega)
  · simp
  · simp [Nat.choose_eq_zero_of_lt h]

end AuxNs3285

open AuxNs3285 in
theorem aux_lem_12574 : AuxNs3285 := by
  intro h_step_5293 E F _ _ _ _ _ _ s v ζ z f aux_sym_8921 aux_sym_6589 hζ hz hzf hf
  have hp1 : 1 < s.p := s.prime.one_lt
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp1)
  set w := s.v (ζ - 1) with h_step_1823
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).mpr hζ1
  have hwp : w ^ (s.p - 1) = s.v (s.p : aux_sym_7787) := ((h_step_5293 s).2.2.2 s.p ζ s.prime hζ).1
  have hw1 : w < 1 := by
    by_contra h
    push_neg at h
    have h1 : 1 ≤ w ^ (s.p - 1) := one_le_pow₀ h
    rw [hwp] at h1
    exact absurd s.lt (not_lt.mpr h1)
  set b : F := algebraMap aux_sym_7787 F (ζ - 1) with h_step_42297
  have hvb : v b = w := aux_sym_6589 _
  have aux_sym_989 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hvb
    exact hw0 hvb.symm
  set aux_sym_5389 : F := algebraMap E F f with h_step_20863
  have hvf : v aux_sym_5389 = 1 := by
    have h : v (aux_sym_5389 - 1) < 1 := lt_of_le_of_lt hf (pow_lt_one₀ zero_le hw1 (by omega))
    simpa using v.map_one_add_of_lt h
  have h_step_27208 : v z = 1 := by
    have h : v z ^ s.p = 1 ^ s.p := by rw [← map_pow, hzf, hvf, one_pow]
    exact (pow_left_inj₀ zero_le zero_le_one (by omega)).mp h
  set e : E := algebraMap aux_sym_7787 E (ζ - 1)⁻¹ with h_step_49467
  have heF : algebraMap E F e = b⁻¹ := by
    rw [h_step_49467, ← IsScalarTower.algebraMap_apply, map_inv₀]
  set y : F := (z - 1) / b with h_step_54288
  set P : E[X] := (X + C e) ^ s.p - C (f * e ^ s.p) with h_step_27095
  have h_step_14558 : P.map (algebraMap E F) = (X + C b⁻¹) ^ s.p - C (aux_sym_5389 * b⁻¹ ^ s.p) := by
    rw [h_step_27095, h_step_20863, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, map_mul, map_pow, heF]
  have hyb : y + b⁻¹ = z * b⁻¹ := by
    rw [h_step_54288, div_eq_mul_inv]
    ring
  have h_step_33559 : aeval y P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, h_step_14558]
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_C]
    rw [hyb, mul_pow, hzf]
    ring
  have h_step_9049 : ((X + C e) ^ s.p).natDegree = s.p := natDegree_pow_X_add_C _ _
  have h_step_1237 : P.Monic := by
    rw [h_step_27095]
    refine ((monic_X_add_C e).pow _).sub_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree ((monic_X_add_C e).pow _).ne_zero, h_step_9049]
    exact_mod_cast s.prime.pos
  have hPdeg : P.natDegree ≤ s.p := by
    rw [h_step_27095]
    refine (natDegree_sub_le _ _).trans ?_
    rw [h_step_9049, natDegree_C]
    exact max_le le_rfl (Nat.zero_le _)
  have hint : IsIntegral E y := ⟨P, h_step_1237, by rwa [aeval_def] at h_step_33559⟩
  have htop : E⟮y⟯ = ⊤ := by
    rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
    have hz' : z = 1 + algebraMap E F (algebraMap aux_sym_7787 E (ζ - 1)) * y := by
      rw [← IsScalarTower.algebraMap_apply, ← h_step_42297, h_step_54288, mul_div_cancel₀ _ aux_sym_989]
      ring
    rw [hz']
    exact add_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E y))
  have aux_sym_2099 : minpoly E y = P := by
    have h_step_13311 : (minpoly E y).natDegree = s.p := by
      rw [← adjoin.finrank hint, htop, finrank_top', aux_sym_8921]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_1237 (minpoly.dvd E y h_step_33559)
      (by rw [h_step_13311]; exact hPdeg)).symm
  refine ⟨hint, htop, ?_, ?_⟩
  · intro i
    rw [aux_sym_2099, ← coeff_map, h_step_14558, coeff_sub, coeff_X_add_C_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, ↓reduceIte]
      rw [show b⁻¹ ^ s.p - aux_sym_5389 * b⁻¹ ^ s.p = b⁻¹ ^ s.p * (1 - aux_sym_5389) by ring, map_mul, map_pow, map_inv₀, hvb,
        v.map_sub_swap]
      calc w⁻¹ ^ s.p * v (aux_sym_5389 - 1) ≤ w⁻¹ ^ s.p * w ^ s.p := mul_le_mul_of_nonneg_left hf zero_le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
    · rw [if_neg hi.ne', sub_zero, map_mul, map_pow, map_inv₀, hvb,
        ← map_natCast (algebraMap aux_sym_7787 F) (s.p.choose i), aux_sym_6589]
      calc w⁻¹ ^ (s.p - i) * s.v ((s.p.choose i : ℕ) : aux_sym_7787) ≤ w⁻¹ ^ (s.p - i) * w ^ (s.p - i) :=
            mul_le_mul_of_nonneg_left (le_of_nnreal_lem_110 s w hw1.le hwp hi.ne') zero_le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
  · rw [aux_sym_2099, h_step_27095, derivative_sub, derivative_C, sub_zero, derivative_X_add_C_pow]
    simp only [map_mul, aeval_C, map_pow, map_add, aeval_X, heF, map_natCast]
    rw [hyb]
    simp only [map_mul, map_pow, map_inv₀, h_step_27208, hvb, one_mul]
    rw [← map_natCast (algebraMap aux_sym_7787 F) s.p, aux_sym_6589, ← hwp, ← mul_pow, mul_inv_cancel₀ hw0, one_pow]

end aux_sym_5167.aux_sym_6953.Dual.Lift
