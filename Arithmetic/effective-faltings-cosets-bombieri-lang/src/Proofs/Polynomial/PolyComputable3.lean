module
public import Proofs.Polynomial.PolyCoprimeComputable
public import Proofs.Polynomial.PolyCoprimeSqrtLt
public import Proofs.Polynomial.PolyCoprimeFinsuppLt

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Polynomial

def auxDef_13639 (c : ℕ) : ℕ := max (auxDef_3512 c) (max auxDef_4187 64)

theorem aux_mono_lem_105 : Monotone auxDef_13639 :=
  fun _ _ hab => max_le_max (aux_mono_lem_100 hab) le_rfl

theorem computable_lem_756 : Primrec auxDef_13639 :=
  Primrec.nat_max.comp computable_lem_768 (Primrec.const _)

theorem aux_lt_lem_713 {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffDef_20 K) {n d k y l : ℕ}
    (h : coprimeDef_18 n d k y l) : k < auxDef_13639 (K 30 (600 ^ 30) 1) := by
  by_contra hk
  rw [not_lt] at hk
  have hH := aux_lt_lem_816 hK h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_step_27671 | h_step_27671
  · obtain rfl : l = 2 := by omega
    have h2 := lt_of_coprime_lem_8        hn hd hnd hy hH
    have : auxDef_4187 ≤          k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := aux_lt_lem_655 ⟨hn, hd, hnd, hl, hy⟩ h_step_27671 hH
    have : 64 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end AuxNs3019
