module
public import Proofs.Computability.Computable111

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs1979

theorem computable_lem_284 (a b : ℕ) : Computable fun j : ℕ => a * j + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computable_lem_634 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun j => f j * g j :=
  Primrec.nat_mul.to_comp.comp hf hg

end AuxNs1979

open AuxNs1979 in
theorem aux_lem_32121 : AuxNs1979 := by
  intro K hK
  have hk : Computable fun j : ℕ => K (5 * j + 4) := hK.comp (computable_lem_284 5 4)
  have aux_sym_969 : Computable fun j : ℕ => K (5 * j + 4) * K (5 * j + 4) := computable_lem_634 hk hk
  have h_step_54209 := computable_lem_634 aux_sym_969 aux_sym_969
  have h := computable_lem_634 (computable_lem_634 (Computable.const 16) h_step_54209) (computable_lem_284 10 11)
  refine h.of_eq fun j => ?_
  simp only [auxDef_12560]
  ring

end aux_sym_5167.AuxNs3164.AuxNs3439
