module

public import Proofs.Weierstrass.WeierstrassNumberFieldPoly7

@[expose] public section

namespace AuxNs3019.AuxNs4284

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_595 : Primrec₂ aux_sym_11029 :=
  computable_lem_48.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (computable_lem_48.comp (Primrec.const 27) (Primrec.nat_mul.comp Primrec.fst Primrec.snd)))
    Primrec.fst

private theorem computable_lem_769 : Primrec₂ aux_sym_6625 :=
  Primrec.nat_mul.comp Primrec.fst
    (computable_lem_48.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))

private theorem computable_lem_168 : Primrec auxDef_11685 :=
  Primrec.nat_mul.comp (Primrec.const _) (computable_lem_48.comp Primrec.id (Primrec.const 13))

theorem aux_lem_24922 : AuxNs6358 := by
  refine ⟨computable_lem_168.to_comp, fun A hA => ?_⟩
  have hI : Computable (auxDef_11648 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 43)
        (hA.comp Computable.id (Computable.const 3599)))
      (Computable.const 3800)
  have hH : Computable₂ (aux_decl_510 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 85) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hI.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hC : Computable₂ (auxDef_11212 A) :=
    computable_lem_595.to_comp.comp Computable.fst hH
  exact ⟨hI, hH, hC, computable_lem_769.to_comp.comp Computable.fst hC⟩

end AuxNs3019.AuxNs4284
