module
public import Proofs.AbelianHeights.CorollariesCoprimeSeparableCoeff

@[expose] public section

namespace Corollaries

open AbcStatement Real WeierstrassCurve

private theorem log_ne_zero_lem_30 (A B : ℤ) : 0 < logAbsDef A B :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private theorem log_abs_le_lem_122 (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ logAbsDef A B := by
  unfold logAbsDef
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hA : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA
      have h2 : (1 : ℝ) ≤ |(A : ℝ)| ^ 2 := one_le_pow₀ h1
      nlinarith [abs_nonneg (A : ℝ)]
  have hB : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hB
      rw [← sq_abs]
      nlinarith
  exact max_le_max (max_le_max hA hB) le_rfl

private theorem abelian_heights_eq_lem_2926 {q : ℚ} {m : ℤ} (h : q ^ 2 = m) :
    ∃ k : ℤ, q = k := by
  have hden : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h1 : q.den = 1 := by
    simpa using hden
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h1).symm⟩

private theorem abelian_heights_eq_lem_2098 {A B : ℤ} {x y : ℚ}
    (h : (abelianHeightsDef_798 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).1 h.1
  simpa [abelianHeightsDef_798] using h'

private theorem log_abs_eq_lem_26 {A B X : ℤ} {y : ℚ}
    (h : (abelianHeightsDef_798 A B).toAffine.Nonsingular (X : ℚ) y) :
    (Affine.Point.some (X : ℚ) y h : WittSubspaceStruct44 A B).naiveHeight =
      Real.log (max |(X : ℝ)| 1) := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep, Rat.logHeight₁_eq_log_max]

private theorem abelian_heights_le_lem_40 {c : ℕ} {C : ℝ} (hc : IsCoreArithmeticEqPred524 c)
    (hC : IsAbsNeZeroPred38 C) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) (Q : WittSubspaceStruct44 A B)
    (hQ : IsAbsPropPred58 Q) :
    logHeightDef_4 Q ≤ ((c : ℝ) + C) * logAbsDef A B := by
  have h_eq_hyp_3334 := (abs_le.1 (hC A B hD Q)).2
  have h_eq_hyp_6652 : Q.naiveHeight ≤ (c : ℝ) * logAbsDef A B := by
    cases Q with
    | zero => exact hQ.elim
    | some x y h =>
      obtain ⟨X, rfl⟩ := hQ
      obtain ⟨Y, rfl⟩ := abelian_heights_eq_lem_2926 (m := X ^ 3 + A * X + B)
        (by rw [abelian_heights_eq_lem_2098 h]; push_cast; ring)
      have hYX : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast abelian_heights_eq_lem_2098 h
      rw [log_abs_eq_lem_26]
      have hL := hc A B X Y hD hYX _ (le_max_left _ _) (le_max_right _ _)
      calc Real.log (max |(X : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hL
        _ ≤ (c : ℝ) * logAbsDef A B :=
          mul_le_mul_of_nonneg_left (log_abs_le_lem_122 A B) (Nat.cast_nonneg _)
  linarith

theorem abelian_heights_eq_lem_3090 : IsAbelianHeightsEqPred632 := by
  intro c D hH h_step_hyp_44120 h_step_hyp_40504 hHL A B hD hR P hP n hn
  obtain ⟨hc, h_step_hyp_54798⟩ := h_step_hyp_40504
  have h_lt_hyp_780 : (0 : ℝ) < D := one_div_pos.mp hc
  have matrix_eq_zero_lem_168 := log_ne_zero_lem_30 A B
  have h1 := h_step_hyp_54798 A B hD hR P hP
  have h2 := hH.2.1 A B hD P n
  have h3 := abelian_heights_le_lem_40 hHL h_step_hyp_44120 hD (n • P) hn
  have h4 : ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * logAbsDef A B ≤
      ((c : ℝ) + abelianHeightsDef_22) * logAbsDef A B :=
    calc ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * logAbsDef A B
        = (n : ℝ) ^ 2 * (1 / (D : ℝ) * logAbsDef A B) := by ring
      _ ≤ (n : ℝ) ^ 2 * logHeightDef_4 P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = logHeightDef_4 (n • P) := h2.symm
      _ ≤ ((c : ℝ) + abelianHeightsDef_22) * logAbsDef A B := h3
  have h5 : (n : ℝ) ^ 2 ≤ ((c : ℝ) + abelianHeightsDef_22) * D := by
    have core_arithmetic_eq_lem_23628 := le_of_mul_le_mul_right h4 matrix_eq_zero_lem_168
    rwa [← div_eq_mul_one_div, div_le_iff₀ h_lt_hyp_780] at core_arithmetic_eq_lem_23628
  have h7 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_le_self_sq n
  have h_step_hyp_48100 : (n.natAbs : ℝ) ≤ (((c + abelianHeightsDef_22) * D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h_step_hyp_48100

end Corollaries
