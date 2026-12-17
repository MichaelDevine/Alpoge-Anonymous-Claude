module
public import Proofs.MvPolynomial.MvpolyFinsetAeval
public import Proofs.General.AuxLemmas212

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem computable_lem_632 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_lem_326 : Primrec auxDef_10239 :=
  computable_lem_632.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)

theorem computable_lem_684 : Primrec auxDef_969 :=
  Primrec.nat_mul.comp (Primrec.const 8)
    (computable_lem_632.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 3))

theorem computable_lem_879 : Primrec auxDef_13583 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (computable_lem_632.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 4))

theorem computable_lem_385 : Primrec₂ auxDef_5193 :=
  Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_add.comp (computable_lem_879.comp Primrec.fst)
      Primrec.fst) (Primrec.const 1))

theorem computable_lem_371 : Primrec₂ auxDef_461 :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (computable_lem_879.comp Primrec.fst) Primrec.fst)
              (Primrec.const 1))
            computable_lem_385)
          Primrec.snd)
        Primrec.snd))
    (Primrec.nat_mul.comp Primrec.snd Primrec.fst)

theorem computable_lem_27 {T : ℕ → ℕ} (hT : Computable T) :
    Computable₂ (auxDef_8019 T) :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp computable_lem_385.to_comp (Computable.const 1)))

theorem computable_lem_243 {T C : ℕ → ℕ} (hT : Computable T)
    (hC : Computable C) : Computable₂ (auxDef_5424 T C) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd computable_lem_371.to_comp)
      Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp computable_lem_385.to_comp (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.fst (hT.comp Computable.fst))
        (hC.comp Computable.fst)))

theorem aux_lem_2361 (h₁ : mvpolyFinsetSumDef_16)
    (h₂ : mvpolyDef_176) (h₃ : mvpolyAevalDef_10) (h₄ : auxDef_8309) :
    mvpolyAevalSumDef_7 auxDef_10239 auxDef_969 :=
  h₄ h₁ h₂ h₃

theorem aux_lem_29807 (h₁ : mvpolyFinsetSumDef_16)
    (h₂ : mvpolyDef_176) (h₃ : mvpolyAevalDef_10) (h₄ : auxDef_8309) :
    computableDef_195 :=
  ⟨auxDef_10239, auxDef_969, computable_lem_326.to_comp,
    computable_lem_684.to_comp, aux_lem_2361 h₁ h₂ h₃ h₄⟩

theorem aux_lem_4251 (h₁ : mvpolyFinsetSumDef_16)
    (h₂ : mvpolyDef_176) (h₃ : mvpolyAevalDef_10) (h₄ : auxDef_8309)
    (h₅ : auxDef_10721) :
    primeCoeffSumDef_4 (auxDef_8019 auxDef_10239)
      (auxDef_5424 auxDef_10239 auxDef_969) (fun _ _ => 0) :=
  h₅ _ _ (aux_lem_2361 h₁ h₂ h₃ h₄)

theorem aux_lem_6023 (h₁ : mvpolyFinsetSumDef_16)
    (h₂ : mvpolyDef_176) (h₃ : mvpolyAevalDef_10) (h₄ : auxDef_8309)
    (h₅ : auxDef_10721) : computableDef_142 :=
  ⟨_, _, _, computable_lem_27 computable_lem_326.to_comp,
    computable_lem_243 computable_lem_326.to_comp
      computable_lem_684.to_comp,
    (Primrec₂.const 0).to_comp,
    aux_lem_4251 h₁ h₂ h₃ h₄ h₅⟩

end aux_sym_5167.aux_sym_6953
