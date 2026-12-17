module
public import Proofs.NumberField.NumberFieldComputableCard

public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_lem_33332 {ε K K' : ℝ} (h : NaturalInequalityAtInternal ε K) (hK : K ≤ K') : NaturalInequalityAtInternal ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma aux_le_lem_10576 (x y k : ℤ) :
    |(x : ℝ)| ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |k| : ℤ) : ℝ) := by
  have h : |x| ^ 3 ≤ max (max (|x| ^ 3) (y ^ 2)) |k| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast h

private lemma aux_le_lem_8793 (ε K : ℝ) (hε : ε < 1 / 5) (hK : auxDef_11964 ε K) (x y : ℤ)
    (hxy : x ^ 3 ≠ y ^ 2) :
    |(x : ℝ)| ^ ((1 - 5 * ε) / 2) ≤ K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) ≤
      ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) :=
    Real.rpow_le_rpow (by positivity) (aux_le_lem_10576 x y _) he
  have h2 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) = |(x : ℝ)| ^ ((1 - 5 * ε) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact h1.trans (hK x y hxy)

private lemma aux_eq_lem_1965 (c : ℝ) (hc : 0 < c) :
    (1 - 5 * (1 / (36 * c + 5))) / 2 = 18 * c / (36 * c + 5) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  field_simp
  ring

private lemma aux_lem_9443 (c : ℝ) (hc : 0 < c) :
    (1 + 1 / (36 * c + 5)) * ((36 * c + 5) / (18 * c)) = 2 + 1 / (3 * c) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  have h' : c ≠ 0 := hc.ne'
  field_simp
  ring

theorem aux_lem_32566 : auxDef_11665 := by
  intro hInt h_step_31185 K hK m x y hxy
  set ε : ℝ := 1 / ((szpiroIndex_2 m : ℝ) + 1) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := (m : ℝ) + 1 with hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have h_step_9407 : ε = 1 / (36 * c + 5) := by
    rw [hε, hc, szpiroIndex_2]
    push_cast
    ring
  have hε0 : 0 < ε := by rw [h_step_9407]; positivity
  have h_step_55810 : ε < 1 / 5 := by
    rw [h_step_9407, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set K' : ℕ := max (K (szpiroIndex_2 m)) 1 with hK'
  have hK1 : (1 : ℝ) ≤ K' := by exact_mod_cast le_max_right _ _
  have h_step_10543 : NaturalInequalityAtInternal ε K' :=
    aux_lem_33332 (hK (szpiroIndex_2 m)) (by exact_mod_cast le_max_left _ _)
  have h_step_6760 : auxDef_11964 ε K' := h_step_31185 ε K' hε0 h_step_55810 hK1 (hInt ε K' h_step_10543)
  set a : ℝ := (1 - 5 * ε) / 2 with ha
  have h_step_31754 : a = 18 * c / (36 * c + 5) := by rw [ha, h_step_9407]; exact aux_eq_lem_1965 c hc0
  have ha0 : 0 < a := by rw [h_step_31754]; positivity
  have h_step_25762 : a⁻¹ = (36 * c + 5) / (18 * c) := by rw [h_step_31754, inv_div]
  have h_step_52088 : a⁻¹ ≤ 3 := by
    rw [h_step_25762, div_le_iff₀ (by positivity)]
    linarith
  have aux_sym_4200 : (1 + ε) * a⁻¹ = 2 + 1 / (3 * c) := by
    rw [h_step_25762, h_step_9407]; exact aux_lem_9443 c hc0
  set k : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hk
  have aux_sym_6640 : 1 ≤ k := by
    have h : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.mpr hxy)
    rw [hk, ← Int.cast_abs]
    exact_mod_cast h
  have aux_sym_6142 : 0 < k := by linarith
  have h_step_7688 : |(x : ℝ)| ^ a ≤ K' * k ^ (1 + ε) := aux_le_lem_8793 ε K' h_step_55810 h_step_6760 x y hxy
  have hK0 : (0 : ℝ) ≤ K' := by linarith
  have hconst : ((auxDef_357 K m : ℕ) : ℝ) = (K' : ℝ) ^ (3 : ℝ) := by
    rw [auxDef_357, ← hK']
    push_cast
    exact (Real.rpow_natCast (K' : ℝ) 3).symm
  have h_step_10229 : (K' : ℝ) ^ a⁻¹ ≤ (K' : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK1 h_step_52088
  have hkle : k ^ (2 + 1 / (3 * c)) ≤ k ^ (2 + 1 / c) := by
    refine Real.rpow_le_rpow_of_exponent_le aux_sym_6640 ?_
    have : 1 / (3 * c) ≤ 1 / c := one_div_le_one_div_of_le hc0 (by linarith)
    linarith
  rw [hconst]
  calc |(x : ℝ)| = (|(x : ℝ)| ^ a) ^ a⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg _) ha0.ne').symm
    _ ≤ (K' * k ^ (1 + ε)) ^ a⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h_step_7688 (inv_nonneg.mpr ha0.le)
    _ = (K' : ℝ) ^ a⁻¹ * k ^ ((1 + ε) * a⁻¹) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg aux_sym_6142.le _), ← Real.rpow_mul aux_sym_6142.le]
    _ = (K' : ℝ) ^ a⁻¹ * k ^ (2 + 1 / (3 * c)) := by rw [aux_sym_4200]
    _ ≤ (K' : ℝ) ^ (3 : ℝ) * k ^ (2 + 1 / c) :=
        mul_le_mul h_step_10229 hkle (Real.rpow_nonneg aux_sym_6142.le _) (Real.rpow_nonneg hK0 _)

end AuxNs3019
