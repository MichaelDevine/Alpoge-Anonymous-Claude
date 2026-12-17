module
public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem computable_lem_24 : Primrec fun n : ℕ => 3 * n + 2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 2)

private theorem computable_lem_676 : Primrec auxDef_12130 :=
  computable_lem_48.comp (Primrec.const 2) (computable_lem_48.comp (Primrec.const 2) Primrec.succ)

private theorem computable_lem_119 : Primrec auxDef_1678 :=
  Primrec.nat_mul.comp (Primrec.const 104)
    (computable_lem_48.comp (computable_lem_676.comp computable_lem_24) (Primrec.const 3))

private theorem computable_lem_208 {C₁ C₂ : ℕ → ℕ} (h₁ : Computable C₁)
    (h₂ : Computable C₂) : Computable (auxDef_4026 C₁ C₂) := by
  have hs := computable_lem_24.to_comp
  have hω : Computable fun n => auxDef_12130 (3 * n + 2) ^ 2 :=
    (computable_lem_48.comp (computable_lem_676.comp computable_lem_24)
      (Primrec.const 2)).to_comp
  have ht : Computable fun n => auxDef_7498 C₁ C₂ (3 * n + 2) :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const 2)
        (computable_lem_119.comp computable_lem_24)).to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (Primrec.nat_add.to_comp.comp (h₁.comp hs) (h₂.comp hs)))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (48 + 2 * auxDef_1803))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 9) hω) ht))
    computable_lem_119.to_comp) h₁

theorem aux_lem_32694 : auxDef_7469 := by
  intro hc K C hK hC
  obtain ⟨hS, hN, -⟩ := hc K C hK hC
  exact computable_lem_208 hS hN

end AuxNs3019.AuxNs531
