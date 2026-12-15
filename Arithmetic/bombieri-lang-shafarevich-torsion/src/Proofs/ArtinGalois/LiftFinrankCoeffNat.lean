module
public import Proofs.ArtinGalois.LiftArtinGaloisNs2676

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

namespace ArtinGaloisNs1454

theorem finrank_coeff_nat_deg_eq_zero_lem_2 {K : Type*} [Ring K] (u : Valuation K ℝ≥0) (n : ℕ) : u (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (u.map_add _ _).trans (max_le ih (by simp))

theorem artin_galois_le_lem_2212 (s : ArtinGaloisDefsNs6) (w : ℝ≥0) (hw : w ≤ 1) (hwp : w ^ (s.p - 1) = s.v (s.p : ArtinGaloisStruct462)) {i : ℕ}
    (hi : i ≠ 0) : s.v ((s.p.choose i : ℕ) : ArtinGaloisStruct462) ≤ w ^ (s.p - i) := by
  rcases lt_trichotomy i s.p with h | rfl | h
  · obtain ⟨m, hm⟩ := s.prime.dvd_choose_self hi h
    rw [hm, Nat.cast_mul, map_mul]
    calc s.v (s.p : ArtinGaloisStruct462) * s.v (m : ArtinGaloisStruct462) ≤ s.v (s.p : ArtinGaloisStruct462) * 1 :=
          mul_le_mul_of_nonneg_left (finrank_coeff_nat_deg_eq_zero_lem_2 _ m) zero_le
      _ = w ^ (s.p - 1) := by rw [mul_one, hwp]
      _ ≤ w ^ (s.p - i) := pow_le_pow_of_le_one zero_le hw (by omega)
  · simp
  · simp [Nat.choose_eq_zero_of_lt h]

end ArtinGaloisNs1454

open ArtinGaloisNs1454 in
theorem artin_galois_lt_lem_334 : ArtinGaloisNs1454 := by
  intro h_le_hyp_1434 E F _ _ _ _ _ _ s v ζ z f IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_15176 hζ hz hzf hf
  have hp1 : 1 < s.p := s.prime.one_lt
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp1)
  set w := s.v (ζ - 1) with h_step_hyp_2108
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).mpr hζ1
  have hwp : w ^ (s.p - 1) = s.v (s.p : ArtinGaloisStruct462) := ((h_le_hyp_1434 s).2.2.2 s.p ζ s.prime hζ).1
  have hw1 : w < 1 := by
    by_contra h
    push_neg at h
    have h1 : 1 ≤ w ^ (s.p - 1) := one_le_pow₀ h
    rw [hwp] at h1
    exact absurd s.lt (not_lt.mpr h1)
  set b : F := algebraMap ArtinGaloisStruct462 F (ζ - 1) with h_step_hyp_47810
  have hvb : v b = w := core_arithmetic_eq_lem_15176 _
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hvb
    exact hw0 hvb.symm
  set IsArtinGaloisExistsPred252 : F := algebraMap E F f with h_mem_hyp_1680
  have hvf : v IsArtinGaloisExistsPred252 = 1 := by
    have h : v (IsArtinGaloisExistsPred252 - 1) < 1 := lt_of_le_of_lt hf (pow_lt_one₀ zero_le hw1 (by omega))
    simpa using v.map_one_add_of_lt h
  have h_step_hyp_30824 : v z = 1 := by
    have h : v z ^ s.p = 1 ^ s.p := by rw [← map_pow, hzf, hvf, one_pow]
    exact (pow_left_inj₀ zero_le zero_le_one (by omega)).mp h
  set e : E := algebraMap ArtinGaloisStruct462 E (ζ - 1)⁻¹ with h_step_hyp_55846
  have heF : algebraMap E F e = b⁻¹ := by
    rw [h_step_hyp_55846, ← IsScalarTower.algebraMap_apply, map_inv₀]
  set y : F := (z - 1) / b with h_step_hyp_61354
  set P : E[X] := (X + C e) ^ s.p - C (f * e ^ s.p) with h_step_hyp_30688
  have h_step_hyp_16526 : P.map (algebraMap E F) = (X + C b⁻¹) ^ s.p - C (IsArtinGaloisExistsPred252 * b⁻¹ ^ s.p) := by
    rw [h_step_hyp_30688, h_mem_hyp_1680, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, map_mul, map_pow, heF]
  have hyb : y + b⁻¹ = z * b⁻¹ := by
    rw [h_step_hyp_61354, div_eq_mul_inv]
    ring
  have h_step_hyp_38010 : aeval y P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, h_step_hyp_16526]
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_C]
    rw [hyb, mul_pow, hzf]
    ring
  have h_nat_deg_eq_hyp_6 : ((X + C e) ^ s.p).natDegree = s.p := natDegree_pow_X_add_C _ _
  have h_step_hyp_1450 : P.Monic := by
    rw [h_step_hyp_30688]
    refine ((monic_X_add_C e).pow _).sub_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree ((monic_X_add_C e).pow _).ne_zero, h_nat_deg_eq_hyp_6]
    exact_mod_cast s.prime.pos
  have hPdeg : P.natDegree ≤ s.p := by
    rw [h_step_hyp_30688]
    refine (natDegree_sub_le _ _).trans ?_
    rw [h_nat_deg_eq_hyp_6, natDegree_C]
    exact max_le le_rfl (Nat.zero_le _)
  have hint : IsIntegral E y := ⟨P, h_step_hyp_1450, by rwa [aeval_def] at h_step_hyp_38010⟩
  have htop : E⟮y⟯ = ⊤ := by
    rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
    have hz' : z = 1 + algebraMap E F (algebraMap ArtinGaloisStruct462 E (ζ - 1)) * y := by
      rw [← IsScalarTower.algebraMap_apply, ← h_step_hyp_47810, h_step_hyp_61354, mul_div_cancel₀ _ polynomial_rings_eq_lem_496]
      ring
    rw [hz']
    exact add_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E y))
  have artin_galois_exists_of_submodule_matrix_lem : minpoly E y = P := by
    have h_finrank_le_hyp_42 : (minpoly E y).natDegree = s.p := by
      rw [← adjoin.finrank hint, htop, finrank_top', IsPolyCoeffNatDegLePred6]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_hyp_1450 (minpoly.dvd E y h_step_hyp_38010)
      (by rw [h_finrank_le_hyp_42]; exact hPdeg)).symm
  refine ⟨hint, htop, ?_, ?_⟩
  · intro i
    rw [artin_galois_exists_of_submodule_matrix_lem, ← coeff_map, h_step_hyp_16526, coeff_sub, coeff_X_add_C_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, ↓reduceIte]
      rw [show b⁻¹ ^ s.p - IsArtinGaloisExistsPred252 * b⁻¹ ^ s.p = b⁻¹ ^ s.p * (1 - IsArtinGaloisExistsPred252) by ring, map_mul, map_pow, map_inv₀, hvb,
        v.map_sub_swap]
      calc w⁻¹ ^ s.p * v (IsArtinGaloisExistsPred252 - 1) ≤ w⁻¹ ^ s.p * w ^ s.p := mul_le_mul_of_nonneg_left hf zero_le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
    · rw [if_neg hi.ne', sub_zero, map_mul, map_pow, map_inv₀, hvb,
        ← map_natCast (algebraMap ArtinGaloisStruct462 F) (s.p.choose i), core_arithmetic_eq_lem_15176]
      calc w⁻¹ ^ (s.p - i) * s.v ((s.p.choose i : ℕ) : ArtinGaloisStruct462) ≤ w⁻¹ ^ (s.p - i) * w ^ (s.p - i) :=
            mul_le_mul_of_nonneg_left (artin_galois_le_lem_2212 s w hw1.le hwp hi.ne') zero_le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
  · rw [artin_galois_exists_of_submodule_matrix_lem, h_step_hyp_30688, derivative_sub, derivative_C, sub_zero, derivative_X_add_C_pow]
    simp only [map_mul, aeval_C, map_pow, map_add, aeval_X, heF, map_natCast]
    rw [hyb]
    simp only [map_mul, map_pow, map_inv₀, h_step_hyp_30824, hvb, one_mul]
    rw [← map_natCast (algebraMap ArtinGaloisStruct462 F) s.p, core_arithmetic_eq_lem_15176, ← hwp, ← mul_pow, mul_inv_cancel₀ hw0, one_pow]

end Arithmetic2.AbelianHeights.Dual.Lift
