module
public import Proofs.Computability.LogComputable2
public import Proofs.Polynomial.PolyFinsetCoeffMem
public import Proofs.Polynomial.PolyFinsetCoeffLe3
public import Proofs.Polynomial.PolyLogCoeffLe
public import Proofs.ZMod.ZmodPrimeLog3
public import Proofs.ZMod.ZmodPrimeLogLt

@[expose] public section

namespace AuxNs3019.AuxNs6292

open aux_sym_4157

private theorem aux_le_lem_7865 {ε : ℝ} {K : ℕ} (hK : NaturalInequalityAtInternal ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hK 1 1 2 one_pos one_pos (by simp) rfl
    norm_num at this
  · exact_mod_cast h

theorem log_lem_41 {K : ℕ} (hK : NaturalInequalityAtInternal (1 / (((23 : ℕ) : ℝ) + 1)) K) :
    primeLogFinsetDef_11 (84 + 24 * Nat.log 2 K) :=
  aux_lem_12602 K
    (aux_lem_20683 (by positivity) (aux_le_lem_7865 hK) hK)

theorem aux_lem_964 (hG : logDef_137) {e K : ℕ}
    (hK : NaturalInequalityAtInternal (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K) :
    polyCoeffEvalDef_4 (e + 2) (logDef_50 K (e + 2)) :=
  aux_lem_9247 hG aux_lem_9967 aux_lem_7375 e K
    (aux_lem_27627 (by positivity) hK)

theorem aux_lem_13707 (hτ : cardDef_85) {K : ℕ}
    (hK : NaturalInequalityAtInternal (1 / (((1 : ℕ) : ℝ) + 1)) K) : primeDef_85 (logDef_35 K) :=
  aux_lem_5267 hτ K (aux_lem_13199 (by positivity) hK)

theorem aux_lem_12852 (hG : logDef_137) (h_step_14129 : logDef_18)
    (hτ : cardDef_85) {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) :
    logDef_90 K :=
  aux_lem_15699 hG aux_lem_9967 aux_lem_7375
    aux_lem_9247 aux_lem_12602 h_step_14129 hτ
    aux_lem_5267 hK

end AuxNs3019.AuxNs6292
