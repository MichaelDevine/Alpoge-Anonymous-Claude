module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

private theorem computable_eq_lem_904 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_eq_lem_992 {K : ℕ → ℕ} (hK : Computable K) {a : ℕ → ℕ}
    (ha : Primrec a) (e : ℕ) : Computable fun m => max (K (a m)) 1 ^ e := by
  have hmax : Primrec fun n : ℕ => max n 1 :=
    Primrec.nat_max.comp Primrec.id (Primrec.const 1)
  have deriv_coeff_nat_deg_le_lem_6 : Primrec fun n : ℕ => max n 1 ^ e :=
    computable_eq_lem_904.comp hmax (Primrec.const e)
  exact deriv_coeff_nat_deg_le_lem_6.to_comp.comp (hK.comp ha.to_comp)

private theorem core_arithmetic_eq_lem_4226 : Primrec szpiroIndex := by
  show Primrec fun m => 36 * m + 40
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

private theorem computable_eq_lem_302 : Primrec abelianHeightsDef_130 := by
  show Primrec fun m => 3 * m + 7
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 7)

private theorem computable_prop_lem_88 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (abelianHeightsDef_658 K) := by
  show Computable fun m => 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex m)) 1 ^ 7
  exact (Primrec.nat_mul.comp (Primrec.const (6 ^ 12 * 36 ^ 7)) Primrec.id).to_comp.comp
    (computable_eq_lem_992 hK core_arithmetic_eq_lem_4226 7)

theorem computable_eq_lem_1046 : IsComputableEqPred126 := by
  intro K hK
  refine ⟨?_, ?_, computable_prop_lem_88 hK, ?_, ?_, ?_, ?_⟩
  · exact computable_eq_lem_992 hK core_arithmetic_eq_lem_4226 3
  · exact computable_eq_lem_992 hK core_arithmetic_eq_lem_4226 7
  · show Computable fun X => abelianHeightsDef_658 K 0 * X ^ 7
    exact (Primrec.nat_mul.comp (Primrec.const (abelianHeightsDef_658 K 0))
      (computable_eq_lem_904.comp Primrec.id (Primrec.const 7))).to_comp
  · show Computable fun m => 2 * max (K (abelianHeightsDef_130 m)) 1 + 8
    have h := computable_eq_lem_992 hK computable_eq_lem_302 1
    simp only [pow_one] at h
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 8)).to_comp.comp h
  · show Computable fun m => 3888 * max (K (abelianHeightsDef_130 m)) 1 ^ 2
    exact (Primrec.nat_mul.comp (Primrec.const 3888) Primrec.id).to_comp.comp
      (computable_eq_lem_992 hK computable_eq_lem_302 2)
  · show Computable fun m => (14 * m + 14) ^ 2 ^ (7 * m + 7) * abelianHeightsDef_658 K 0
    have hbase : Primrec fun m : ℕ => 14 * m + 14 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) Primrec.id)
        (Primrec.const 14)
    have matrix_linear_eq_lem_5150 : Primrec fun m : ℕ => 2 ^ (7 * m + 7) :=
      computable_eq_lem_904.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id)
          (Primrec.const 7))
    exact (Primrec.nat_mul.comp (computable_eq_lem_904.comp hbase matrix_linear_eq_lem_5150)
      (Primrec.const (abelianHeightsDef_658 K 0))).to_comp

end Corollaries
