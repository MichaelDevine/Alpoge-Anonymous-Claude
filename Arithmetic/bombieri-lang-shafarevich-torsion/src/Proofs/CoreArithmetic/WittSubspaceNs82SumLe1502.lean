module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open Finset

private theorem sum_le_lem_1502 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have deriv_coeff_nat_deg_le_lem_6 : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [deriv_coeff_nat_deg_le_lem_6]
    nlinarith

private theorem coeff_abs_le_of_finrank_lem (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := sum_le_lem_1502 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem core_arithmetic_le_lem_2560 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * wittSubspaceDef_242 q m + 9 * d * q) ≤ matrixLinearDef_290 s m κ d q t := by
  have hr : 1 ≤ wittSubspaceDef_336 q t ^ 4 := Nat.one_le_pow _ _ (by unfold wittSubspaceDef_336; positivity)
  have hE : 1 ≤ absDef_384 q s (wittSubspaceDef_312 s q t) m κ := by unfold absDef_384; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ absDef_218 d q s (wittSubspaceDef_312 s q t) m κ (d + 1) := by
    simp only [absDef_218]; nlinarith
  unfold matrixLinearDef_290 IsCardLePred44
  set X := wittSubspaceDef_902 s (wittSubspaceDef_312 s q t) m + wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m
  set K' := wittSubspaceDef_242 q m
  set G := absDef_218 d q s (wittSubspaceDef_312 s q t) m κ (d + 1)
  set R := wittSubspaceDef_336 q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem core_arithmetic_le_lem_3468 (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : CoreArithmeticNs2806 (wittSubspaceDef_336 q t) → ℝ)
    (matrix_eq_zero_lem_168 : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ wittSubspaceDef_260 q (wittSubspaceDef_336 q t) (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A J w) ∧
      wittSubspaceDef_260 q (wittSubspaceDef_336 q t) (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < wittSubspaceDef_336 q t := by unfold wittSubspaceDef_336; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [wittSubspaceDef_260, wittSubspaceDef_794]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (wittSubspaceDef_336 q t : ℝ) * ((q * h - A + o) / (wittSubspaceDef_336 q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) matrix_eq_zero_lem_168]
  nlinarith [mul_nonneg (mul_nonneg ho matrix_eq_zero_lem_168.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem core_arithmetic_exists_lem_362 : IsWittSubspaceLePred182 := by
  intro d q t s m κ h o A w hd hq hh ho h_le_hyp_3500 _ _ j hj1 h_lt_hyp_170
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have matrix_eq_zero_lem_168 : 0 < wittSubspaceDef_702 d q m h := by unfold wittSubspaceDef_702; positivity
  obtain ⟨h_step_hyp_11948, h_eq_hyp_6708⟩ := core_arithmetic_le_lem_3468 q t hq h o A (wittSubspaceDef_702 d q m h) w matrix_eq_zero_lem_168 hh ho
  have hk : 10 * (d : ℝ) * (2 * (wittSubspaceDef_242 q m : ℝ) + 9 * d * q) ≤ (matrixLinearDef_290 s m κ d q t : ℝ) := by
    exact_mod_cast core_arithmetic_le_lem_2560 s m κ d q t hd hq
  simp only [absDef_528, absDef_218, absDef_384]
  push_cast
  set J := wittSubspaceDef_702 d q m h with h_log_height_sum_hyp_2
  set χ := wittSubspaceDef_260 q (wittSubspaceDef_336 q t) (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A J w)
  set K := (wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m : ℝ)
  set k := (matrixLinearDef_290 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := coeff_abs_le_of_finrank_lem d K κ hd' hK hκ i
  have val_fld_5594 : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg val_fld_5594 h_step_hyp_11948, ?_⟩
  have hG : 8 ≤ G := by
    have h_dvd_hyp_98 : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have h_le_hyp_7954 : J ≤ h * k := by
    rw [h_log_height_sum_hyp_2, wittSubspaceDef_702]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have core_arithmetic_exists_lem_758 : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (wittSubspaceDef_242 q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have h_le_hyp_7752 : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ core_arithmetic_exists_lem_758 matrix_eq_zero_lem_168]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC h_eq_hyp_6708 h_step_hyp_11948 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_3500 (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize h_le_hyp_7752
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key matrix_eq_zero_lem_168.le
    _ = G * (d * (h - o) / J) := by ring

end Arithmetic2.WittSubspaceNs82
