module
public import Proofs.Polynomial.PolyPrimeLog3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real WeierstrassCurve

private theorem aux_lt_lem_1138 (A B : ℤ) : 0 < logDef_64 A B :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private theorem log_le_lem_514 (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ logDef_64 A B := by
  unfold logDef_64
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

private theorem aux_eq_lem_15003 {q : ℚ} {m : ℤ} (h : q ^ 2 = m) :
    ∃ k : ℤ, q = k := by
  have hden : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h1 : q.den = 1 := by
    simpa using hden
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h1).symm⟩

private theorem aux_eq_lem_10793 {A B : ℤ} {x y : ℚ}
    (h : (weierstrassDef_71 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).1 h.1
  simpa [weierstrassDef_71] using h'

private theorem log_lem_60 {A B X : ℤ} {y : ℚ}
    (h : (weierstrassDef_71 A B).toAffine.Nonsingular (X : ℚ) y) :
    (Affine.Point.some (X : ℚ) y h : auxDef_2138 A B).naiveHeight =
      Real.log (max |(X : ℝ)| 1) := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep, Rat.logHeight₁_eq_log_max]

private theorem aux_le_lem_358 {c : ℕ} {C : ℝ} (hc : auxDef_2528 c)
    (hC : auxDef_6322 C) {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) (Q : auxDef_2138 A B)
    (hQ : auxDef_12862 Q) :
    filterDef_7 Q ≤ ((c : ℝ) + C) * logDef_64 A B := by
  have h_step_18966 := (abs_le.1 (hC A B hD Q)).2
  have h_step_38231 : Q.naiveHeight ≤ (c : ℝ) * logDef_64 A B := by
    cases Q with
    | zero => exact hQ.elim
    | some x y h =>
      obtain ⟨X, rfl⟩ := hQ
      obtain ⟨Y, rfl⟩ := aux_eq_lem_15003 (m := X ^ 3 + A * X + B)
        (by rw [aux_eq_lem_10793 h]; push_cast; ring)
      have hYX : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast aux_eq_lem_10793 h
      rw [log_lem_60]
      have hL := hc A B X Y hD hYX _ (le_max_left _ _) (le_max_right _ _)
      calc Real.log (max |(X : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hL
        _ ≤ (c : ℝ) * logDef_64 A B :=
          mul_le_mul_of_nonneg_left (log_le_lem_514 A B) (Nat.cast_nonneg _)
  linarith

theorem aux_lem_31759 : auxDef_7338 := by
  intro c D hH h_step_38974 h_step_35765 hHL A B hD hR P hP n hn
  obtain ⟨hc, h_step_48520⟩ := h_step_35765
  have h_step_19598 : (0 : ℝ) < D := one_div_pos.mp hc
  have aux_sym_5952 := aux_lt_lem_1138 A B
  have h1 := h_step_48520 A B hD hR P hP
  have h2 := hH.2.1 A B hD P n
  have h3 := aux_le_lem_358 hHL h_step_38974 hD (n • P) hn
  have h4 : ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * logDef_64 A B ≤
      ((c : ℝ) + auxDef_349) * logDef_64 A B :=
    calc ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * logDef_64 A B
        = (n : ℝ) ^ 2 * (1 / (D : ℝ) * logDef_64 A B) := by ring
      _ ≤ (n : ℝ) ^ 2 * filterDef_7 P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = filterDef_7 (n • P) := h2.symm
      _ ≤ ((c : ℝ) + auxDef_349) * logDef_64 A B := h3
  have h5 : (n : ℝ) ^ 2 ≤ ((c : ℝ) + auxDef_349) * D := by
    have aux_sym_10106 := le_of_mul_le_mul_right h4 aux_sym_5952
    rwa [← div_eq_mul_one_div, div_le_iff₀ h_step_19598] at aux_sym_10106
  have h7 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_le_self_sq n
  have h_step_42554 : (n.natAbs : ℝ) ≤ (((c + auxDef_349) * D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h_step_42554

end AuxNs3019
