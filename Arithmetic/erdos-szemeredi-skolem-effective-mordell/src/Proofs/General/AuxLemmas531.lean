import Proofs.General.AuxLemmas283
import Proofs.Computability.ComputableDefs

namespace aux_sym_5167.aux_sym_6953

open _root_.AuxNs4304

private theorem aux_lem_6938 :
    AuxStruct14 (fun p : ℕ × ℕ => p.1 + p.2) 9 fun p => auxDef_5372 p.1 p.2 := by
  have hx : AuxStruct14 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .aux_sym_363 .fst fun _ => le_self_add
  have hy : AuxStruct14 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .aux_sym_363 .snd fun _ => le_add_self
  have g1 := hx.add (.const (c := 1) (by decide))
  have aux_sym_1112 := hy.pow (.const (c := 2) (by decide))
  have a := g1.mul aux_sym_1112
  have aux_sym_4870 := a.pow (hx.mono (by decide))
  have b := (g1.mono (by decide)).mul aux_sym_4870
  have n := (hy.mono (by decide)).mul b
  have tg := (AuxStruct14.const (c := 2) (by decide)).mul hx
  have h_step_29506 := (hy.mono (by decide)).pow tg
  have aux_sym_6544 := n.pow (.const (c := 2) (by decide))
  have d := (AuxStruct14.const (c := 2) (by decide)).mul aux_sym_6544
  have e := (AuxStruct14.const (c := 4) (by decide)).pow (n.pow (tg.mono (by decide)))
  have f := d.mul (e.mono (by decide))
  have k := aux_sym_4870.pow (h_step_29506.mono (by decide))
  exact f.mul (k.mono (by decide))

theorem aux_lem_13401 : auxDef_9300 := fun g M =>
  (aux_lem_6938.aux_le_lem_7631 (by decide) (g, M)).trans (ack_mono_left _ (by decide))

end aux_sym_5167.aux_sym_6953
