module
public import Proofs.NumberField.NumberFieldComputableCard

@[expose] public section

namespace AuxNs3019

private theorem computable_lem_579 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_636 {K : ℕ → ℕ} (hK : Computable K) {a : ℕ → ℕ}
    (ha : Primrec a) (e : ℕ) : Computable fun m => max (K (a m)) 1 ^ e := by
  have hmax : Primrec fun n : ℕ => max n 1 :=
    Primrec.nat_max.comp Primrec.id (Primrec.const 1)
  have aux_sym_5406 : Primrec fun n : ℕ => max n 1 ^ e :=
    computable_lem_579.comp hmax (Primrec.const e)
  exact aux_sym_5406.to_comp.comp (hK.comp ha.to_comp)

private theorem computable_lem_146 : Primrec szpiroIndex_2 := by
  show Primrec fun m => 36 * m + 40
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

private theorem computable_lem_176 : Primrec aux_sym_1522 := by
  show Primrec fun m => 3 * m + 7
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 7)

private theorem computable_lem_396 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (auxDef_10742 K) := by
  show Computable fun m => 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex_2 m)) 1 ^ 7
  exact (Primrec.nat_mul.comp (Primrec.const (6 ^ 12 * 36 ^ 7)) Primrec.id).to_comp.comp
    (computable_lem_636 hK computable_lem_146 7)

theorem aux_lem_25675 : computableDef_153 := by
  intro K hK
  refine ⟨?_, ?_, computable_lem_396 hK, ?_, ?_, ?_, ?_⟩
  · exact computable_lem_636 hK computable_lem_146 3
  · exact computable_lem_636 hK computable_lem_146 7
  · show Computable fun X => auxDef_10742 K 0 * X ^ 7
    exact (Primrec.nat_mul.comp (Primrec.const (auxDef_10742 K 0))
      (computable_lem_579.comp Primrec.id (Primrec.const 7))).to_comp
  · show Computable fun m => 2 * max (K (aux_sym_1522 m)) 1 + 8
    have h := computable_lem_636 hK computable_lem_176 1
    simp only [pow_one] at h
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 8)).to_comp.comp h
  · show Computable fun m => 3888 * max (K (aux_sym_1522 m)) 1 ^ 2
    exact (Primrec.nat_mul.comp (Primrec.const 3888) Primrec.id).to_comp.comp
      (computable_lem_636 hK computable_lem_176 2)
  · show Computable fun m => (14 * m + 14) ^ 2 ^ (7 * m + 7) * auxDef_10742 K 0
    have hbase : Primrec fun m : ℕ => 14 * m + 14 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) Primrec.id)
        (Primrec.const 14)
    have aux_sym_4200 : Primrec fun m : ℕ => 2 ^ (7 * m + 7) :=
      computable_lem_579.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id)
          (Primrec.const 7))
    exact (Primrec.nat_mul.comp (computable_lem_579.comp hbase aux_sym_4200)
      (Primrec.const (auxDef_10742 K 0))).to_comp

end AuxNs3019
