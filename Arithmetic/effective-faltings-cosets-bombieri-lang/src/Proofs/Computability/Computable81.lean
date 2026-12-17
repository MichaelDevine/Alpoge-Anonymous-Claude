module
public import Proofs.Polynomial.PolyComputableCoeff

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

namespace AuxNs5950

theorem computable_lem_338 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun p : ℕ × ℕ => T (p.1 + 1) p.2 :=
  hT.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd

theorem computable_lem_861 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (auxDef_6347 T) := by
  have hq : Computable fun p : ℕ × ℕ => 3 * p.1 :=
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst).to_comp
  exact Primrec.nat_mul.to_comp.comp hq (computable_lem_338 hT)

theorem computable_lem_493 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (auxDef_4717 T) :=
  hT.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).to_comp
    (Computable.const 3)

end AuxNs5950

open AuxNs5950 in
theorem aux_lem_28540 : AuxNs5950 := fun _ hT =>
  ⟨computable_lem_861 hT, computable_lem_493 hT⟩

end aux_sym_5167.AuxNs6011.AuxNs3439
