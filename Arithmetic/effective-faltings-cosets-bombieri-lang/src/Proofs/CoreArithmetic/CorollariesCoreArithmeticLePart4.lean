module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_le_lem_2144 {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma core_arithmetic_eq_lem_3044 (m : ℝ) (hm : 0 ≤ m) :
    6 / (1 - 5 * (1 / (36 * m + 41))) = (36 * m + 41) / (6 * (m + 1)) := by
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  have h3 : 1 - 5 * (1 / (36 * m + 41)) = 36 * (m + 1) / (36 * m + 41) := by
    field_simp
    ring
  rw [h3]
  field_simp
  ring

private lemma core_arithmetic_eq_lem_23988 (m : ℝ) (hm : 0 ≤ m) :
    (1 + 1 / (36 * m + 41)) * (6 / (1 - 5 * (1 / (36 * m + 41)))) = 6 + 1 / (m + 1) := by
  rw [core_arithmetic_eq_lem_3044 m hm]
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem core_arithmetic_eq_lem_12756 : IsCoreArithmeticEqPred2140 := by
  intro hInt h_step_hyp_7690 h_step_hyp_21286 h_step_hyp_20206 K hK m W hΔ artin_galois_exists_of_submodule_matrix_lem
  set n : ℕ := szpiroIndex m with hn
  set K' : ℝ := ((max (K n) 1 : ℕ) : ℝ) with hK'
  set ε : ℝ := 1 / (36 * (m : ℝ) + 41) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_step_hyp_55294 : 1 / ((n : ℝ) + 1) = ε := by
    rw [hn, hε]
    push_cast [szpiroIndex]
    ring_nf
  have hK1 : (1 : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_right _ _
  have h_subset_hyp_216 : ((K n : ℕ) : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_left _ _
  have h_step_hyp_11966 : NaturalInequalityAt ε K' := core_arithmetic_le_lem_2144 (h_step_hyp_55294 ▸ hK n) h_subset_hyp_216
  have hε0 : 0 < ε := by positivity
  have h_le_hyp_15370 : ε < 1 / 5 := by
    rw [hε, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hW := h_step_hyp_20206 ε K' hε0 h_le_hyp_15370 hK1 h_step_hyp_21286 (h_step_hyp_7690 ε K' hε0 h_le_hyp_15370 hK1 (hInt ε K' h_step_hyp_11966)) W hΔ artin_galois_exists_of_submodule_matrix_lem
  set a : ℝ := 6 / (1 - 5 * ε) with ha
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  have matrix_linear_eq_lem_5150 : (1 + ε) * a = 6 + δ := core_arithmetic_eq_lem_23988 m hm
  have h_le_hyp_9924 : a ≤ 7 := by
    rw [ha, hε, core_arithmetic_eq_lem_3044 m hm, div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hN : (0 : ℝ) ≤ abelianHeightsDef_422 W := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K' := zero_le_one.trans hK1
  have h_le_hyp_14488 : K' ^ a ≤ K' ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num; exact h_le_hyp_9924)
  have h_eq_hyp_8478 : (36 : ℝ) ^ (6 + δ) ≤ 36 ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
  have hconst : ((abelianHeightsDef_658 K m : ℕ) : ℝ) = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by
    simp only [abelianHeightsDef_658, hK', hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hconst]
  calc ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ)
      ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        exact_mod_cast max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    _ ≤ 6 ^ 12 * (K' * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε)) ^ a := hW
    _ = 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
          matrix_linear_eq_lem_5150, Real.mul_rpow (by norm_num) hN]
        ring
    _ ≤ 6 ^ 12 * 36 ^ 7 * K' ^ 7 * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN _)
        have h1 : 0 ≤ K' ^ a := Real.rpow_nonneg hK0 _
        have h2 : (0 : ℝ) ≤ 36 ^ (6 + δ) := Real.rpow_nonneg (by norm_num) _
        calc 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) = 6 ^ 12 * (K' ^ a * 36 ^ (6 + δ)) := by ring
          _ ≤ 6 ^ 12 * (K' ^ 7 * 36 ^ 7) := by
            gcongr
          _ = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by ring

end Corollaries
