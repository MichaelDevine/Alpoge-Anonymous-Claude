module
public import Proofs.AbelianHeights.CorollariesLogHeightFinrankPart2

@[expose] public section

namespace Corollaries

private theorem core_arithmetic_eq_lem_18650 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem core_arithmetic_eq_lem_11974 : Primrec₂ abelianHeightsDef_456 := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have matrix_eq_zero_lem_168 : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hc : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have core_arithmetic_eq_lem_3242 : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hd (hc 1)
  have h3 : Primrec fun p : ℕ × ℕ => 3 ^ p.2 := core_arithmetic_eq_lem_18650.comp (hc 3) matrix_eq_zero_lem_168
  have h2 : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) := core_arithmetic_eq_lem_18650.comp (hc 2) core_arithmetic_eq_lem_3242
  have h_eq_hyp_32 : Primrec fun p : ℕ × ℕ => 9 ^ (p.1 * p.2) :=
    core_arithmetic_eq_lem_18650.comp (hc 9) (Primrec.nat_mul.comp hd matrix_eq_zero_lem_168)
  have hbase : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2 h_eq_hyp_32) (hc 1)
  have deriv_coeff_nat_deg_le_lem_6 : Primrec fun p : ℕ × ℕ => (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1) :=
    core_arithmetic_eq_lem_18650.comp hbase core_arithmetic_eq_lem_3242
  have core_arithmetic_eq_lem_7230 : Primrec fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) :=
    Primrec.nat_mul.comp h3 (Primrec.nat_mul.comp hd deriv_coeff_nat_deg_le_lem_6)
  exact core_arithmetic_eq_lem_7230

theorem core_arithmetic_eq_lem_9526 : IsComputableEqPred124 :=
  core_arithmetic_eq_lem_11974.to_comp

end Corollaries
