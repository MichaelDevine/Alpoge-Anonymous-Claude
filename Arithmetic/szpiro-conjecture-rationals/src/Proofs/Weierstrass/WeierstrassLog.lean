import Proofs.General.AuxLemmas1297
import Proofs.General.AuxLemmas1294
import Proofs.Computability.Computable87

namespace aux_sym_5167.AuxNs404.AuxNs88

open aux_sym_4157 AuxNs3019 AuxNs3019.AuxNs531  Real

theorem aux_lem_11272 : weierstrassLogDef_11 :=
  aux_lem_6808 aux_lem_5100 aux_lem_6235

theorem aux_lem_12633 : weierstrassLogDef_6 :=
  aux_lem_12002 aux_lem_5100 aux_lem_1905

theorem szpiro_over_rationals (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimalInternal W)
    (B : ℝ) (hB : B = aux_sym_7981 (1 / ((n + 5 : ℕ) + 1)) (aux_sym_5167.AuxNs2861.integerConstant_2 (n + 5))
      (aux_decl_261 (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ faltingsHeightIntInternal W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct_2 W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine aux_lem_11272 _ _ (by positivity) ?_ ?_ (aux_sym_5167.AuxNs2861.aux_lem_6070 (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ aux_sym_8097 2 (12 * (n + 5) + 90))

end aux_sym_5167.AuxNs404.AuxNs88
