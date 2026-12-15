module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open Arithmetic2.V.EffectiveForm

variable {G G' : ℕ → ℕ}

theorem core_arithmetic_le_lem_3300 (hG : CoreArithmeticNs3170 G) {g n M t : ℕ} (hn : n ≤ g) (hM : M ≤ g) (ht : t ≤ g) :
    n + M + 2 * t + t ^ n + 2 ≤ G^[8] g := by
  have h0 : ∀ {x : ℕ}, x ≤ g → x ≤ G^[0] g := fun hx => hx
  have deriv_coeff_nat_deg_le_lem_6 : t ^ n ≤ G^[1] g := hG.artin_galois_le_of_nat_deg_lem (h0 ht) (h0 hn)
  have htwo : 2 ≤ G^[1] g := by
    have := hG.witt_subspace_le_lem_236 g
    rw [Function.iterate_one]
    omega
  have h_le_hyp_11278 : n + M ≤ G^[2] g :=
    hG.log_le_lem_14 (hG.up (h0 hn) (by norm_num)) (hG.up (h0 hM) (by norm_num))
  have h2t : 2 * t ≤ G^[2] g := hG.tensor_liouville_le_lem_8 htwo (hG.up (h0 ht) (by norm_num))
  have hs₁ : n + M + 2 * t ≤ G^[3] g := hG.log_le_lem_14 h_le_hyp_11278 h2t
  have hs₂ : t ^ n + 2 ≤ G^[3] g := hG.log_le_lem_14 (hG.up deriv_coeff_nat_deg_le_lem_6 (by norm_num)) (hG.up htwo (by norm_num))
  have hs : n + M + 2 * t + (t ^ n + 2) ≤ G^[4] g := hG.log_le_lem_14 hs₁ hs₂
  have := hG.up hs (j := 8) (by norm_num)
  omega

theorem core_arithmetic_le_lem_3088 (hL : Lift G G') {g n t c : ℕ} (hn : n ≤ g) (ht : t ≤ g)
    (hc : c ≤ t ^ n) :
    c + (G (G^[8] g)).factorial ≤ G' g ∧ G (G (G^[8] g)) ≤ G' g ∧ G (G^[8] g) ≤ G' g ∧
      G^[8] g ≤ G (G^[8] g) ∧ 0 < G (G^[8] g) := by
  have hG := hL.1
  have hA : G (G^[8] g) ≤ G^[9] g := (Function.iterate_succ_apply' G 8 g).ge
  have h_step_hyp_40434 : G (G (G^[8] g)) ≤ G^[10] g := hG.abelian_heights_le_lem_2 hA
  have deriv_coeff_nat_deg_le_lem_6 : t ^ n ≤ G^[1] g := hG.artin_galois_le_of_nat_deg_lem (i := 0) ht hn
  have hc' : c ≤ G^[10] g := hG.up (hc.trans deriv_coeff_nat_deg_le_lem_6) (by norm_num)
  have hfac : (G (G^[8] g)).factorial ≤ G^[10] g := hG.core_arithmetic_le_lem_62 hA
  refine ⟨hL.le (hG.log_le_lem_14 hc' hfac) (by norm_num), hL.le h_step_hyp_40434 (by norm_num), hL.le hA (by norm_num),
    (hG.core_arithmetic_le_lem_36 _).le, lt_of_le_of_lt (Nat.zero_le _) (hG.core_arithmetic_le_lem_36 _)⟩

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
