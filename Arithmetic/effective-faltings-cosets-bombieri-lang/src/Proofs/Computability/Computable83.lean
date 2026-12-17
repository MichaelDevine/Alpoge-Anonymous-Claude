module
public import Proofs.NumberField.NumberFieldFinrankComputable3

@[expose] public section

namespace AuxNs3019

private theorem computable_lem_625 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_393 : Primrec₂ auxDef_7222 := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have aux_sym_5952 : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hc : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have aux_sym_1538 : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hd (hc 1)
  have h3 : Primrec fun p : ℕ × ℕ => 3 ^ p.2 := computable_lem_625.comp (hc 3) aux_sym_5952
  have h2 : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) := computable_lem_625.comp (hc 2) aux_sym_1538
  have h_step_256 : Primrec fun p : ℕ × ℕ => 9 ^ (p.1 * p.2) :=
    computable_lem_625.comp (hc 9) (Primrec.nat_mul.comp hd aux_sym_5952)
  have hbase : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2 h_step_256) (hc 1)
  have aux_sym_5406 : Primrec fun p : ℕ × ℕ => (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1) :=
    computable_lem_625.comp hbase aux_sym_1538
  have aux_sym_3246 : Primrec fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) :=
    Primrec.nat_mul.comp h3 (Primrec.nat_mul.comp hd aux_sym_5406)
  exact aux_sym_3246

theorem aux_lem_12320 : computableDef_152 :=
  computable_lem_393.to_comp

end AuxNs3019
