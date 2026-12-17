module
public import Proofs.NumberField.NumberFieldComputableCard

@[expose] public section

namespace AuxNs3019

private lemma aux_le_lem_9216 (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma aux_eq_lem_10517 (x : ℝ) :
    x ^ (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma le_of_weierstrass_lem_8 (K : ℕ → ℕ) (h_step_17875 : weierstrassDef_64 (auxDef_10742 K))
    {X : ℕ} {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (aux_sym_2099 : IsGloballyMinimalInternal W)
    (hX : aux_sym_5228 W ≤ X) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| ≤ (auxDef_7705 K X : ℤ) := by
  have h := h_step_17875 0 W hΔ aux_sym_2099
  rw [aux_eq_lem_10517] at h
  have hN : (aux_sym_5228 W : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) 7
  have h' : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      ((auxDef_7705 K X : ℕ) : ℝ) := by
    rw [auxDef_7705, Nat.cast_mul, Nat.cast_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  exact_mod_cast h'

theorem aux_lem_8571 : auxDef_7875 := by
  intro h_step_17875
  refine ⟨fun K hK m W hΔ aux_sym_2099 => ?_, fun K hK X W hΔ aux_sym_2099 hX => ?_⟩
  · refine le_trans ?_ (h_step_17875 K hK m W hΔ aux_sym_2099)
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right _ _
  · have hB := le_of_weierstrass_lem_8 K (h_step_17875 K hK) hΔ aux_sym_2099 hX
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.cast_le (α := ℤ)).mp <;> rw [Int.natCast_natAbs]
    · exact (aux_le_lem_9216 W.c₄ three_ne_zero).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
    · refine (aux_le_lem_9216 W.c₆ two_ne_zero).trans ?_
      rw [sq_abs]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    · exact (le_max_right _ _).trans hB

end AuxNs3019
