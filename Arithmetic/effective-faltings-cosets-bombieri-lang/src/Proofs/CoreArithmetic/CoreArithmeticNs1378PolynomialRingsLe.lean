module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
open Arithmetic2.V.EffectiveForm

variable {G G' : ℕ → ℕ}

private theorem polynomial_rings_le_lem_1816 (h : CoreArithmeticNs3170 G) (g d : ℕ) : 2 * d * g.factorial ≤ G^[2] (g + d) := by
  have h₁ : d + d ≤ G^[1] (g + d) := h.log_le_lem_14 (i := 0) (by change d ≤ g + d; omega) (by change d ≤ g + d; omega)
  exact h.tensor_liouville_le_lem_8 (i := 1) (by omega) (h.core_arithmetic_le_lem_62 (i := 0) (by change g ≤ g + d; omega))

private theorem log_le_lem_344 (a d g n : ℕ) (hn : a + 2 * d * g.factorial ≤ n) :
    (a : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ n := by
  have diff_on_diff_exists_lem_8 : Real.log (g.factorial : ℝ) ≤ g.factorial := Real.log_le_self (by positivity)
  have hn' : ((a + 2 * d * g.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hd]

theorem log_le_lem_706 (hL : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + d) ∧ G (g + 1) ≤ G^[2] (g + d) ∧ d ≤ G^[2] (g + d) ∧
      G^[7] (g + 1) ≤ G' (g + d) ∧ G (G^[2] (g + d)) ≤ G' (g + d) ∧
      (G (G^[2] (g + d)) : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + d) := h.1 (by omega)
  have hgd := h.core_arithmetic_le_lem_262 1 (g + d)
  have h₂ := h.core_arithmetic_le_lem_262 2 (g + d)
  have h₃ : G (G^[2] (g + d)) ≤ G^[3] (g + d) := h.abelian_heights_le_lem_2 le_rfl
  refine ⟨h.artin_galois_le_of_nat_deg_lem hG (by omega), h.up hG (by norm_num), by omega,
    hL.le (h.core_arithmetic_le_lem_2330 le_rfl (by omega)) (by norm_num), hL.le h₃ (by norm_num), ?_⟩
  refine log_le_lem_344 _ _ _ _ (hL.le (i := 4) (h.log_le_lem_14 (h.up h₃ le_rfl) ?_) (by norm_num))
  exact h.up (polynomial_rings_le_lem_1816 h g d) (by norm_num)

theorem log_le_lem_196 (hL : Lift G G') (g d : ℕ) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + 1) ∧ G (g + 1) ≤ G^[2] (g + 1) ∧ G^[7] (g + 1) ≤ G' g ∧
      G (G^[2] (g + 1)) ≤ G' g ∧
      2 * d * Real.log (g.factorial : ℝ) + G (G^[2] (g + 1) + d) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + 1) := le_rfl
  have h₁ := h.core_arithmetic_le_lem_262 1 (g + 1)
  have hg : g + 1 ≤ G^[1] g := h.core_arithmetic_le_lem_36 g
  have h₂ : G^[2] (g + 1) ≤ G^[3] g := h.core_arithmetic_le_lem_6198 2 hg
  have h₂' : G^[2] (g + 1) ≤ G^[3] (g + d) := h₂.trans (h.core_arithmetic_le_lem_2330 le_rfl (by omega))
  have hd : d ≤ G^[3] (g + d) := by have := h.core_arithmetic_le_lem_262 3 (g + d); omega
  have h₅ : G (G^[2] (g + 1) + d) ≤ G^[5] (g + d) := h.abelian_heights_le_lem_2 (h.log_le_lem_14 h₂' hd)
  refine ⟨h.artin_galois_le_of_nat_deg_lem hG h₁, h.up hG (by norm_num), hL.le (h.core_arithmetic_le_lem_6198 7 hg) (by norm_num),
    hL.le (h.abelian_heights_le_lem_2 h₂) (by norm_num), ?_⟩
  rw [add_comm]
  refine log_le_lem_344 _ _ _ _ (hL.le (i := 6) (h.log_le_lem_14 h₅ ?_) (by norm_num))
  exact h.up (polynomial_rings_le_lem_1816 h g d) (by norm_num)

end Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
