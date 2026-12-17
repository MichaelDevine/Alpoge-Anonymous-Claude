module
public import Proofs.Polynomial.PolyComputableCoeff

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

namespace AuxNs4278

theorem computable_lem_17 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => auxDef_4717 T x.1 :=
  hT.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
    (Primrec.const 1)).to_comp (Computable.const 3)

theorem computable_lem_792 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => 8 * x.1 * (auxDef_4717 T x.1 + 1) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst).to_comp
    (Computable.succ.comp (computable_lem_17 hT))

theorem computable_lem_573 (hB : computableDef_103) {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => auxDef_11682 x.1 x.2.1 (auxDef_4717 T x.1) := by
  have hg : Computable fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, auxDef_4717 T x.1) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (computable_lem_17 hT))
  exact Computable.of_eq (hB.comp hg) fun _ => rfl

end AuxNs4278

open AuxNs4278 in
theorem aux_lem_6316 :
    ∀ (_ : AuxNs1122) (_ : computableDef_103), AuxNs4278 := by
  intro hS hB T hT
  exact (hS.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair ((computable_lem_792 hT).pair (computable_lem_573 hB hT)))))).of_eq
    fun _ => rfl

end aux_sym_5167.AuxNs6011.AuxNs3439
