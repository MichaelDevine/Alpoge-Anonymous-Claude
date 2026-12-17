import Proofs.General.AuxLemmas283
import Proofs.Computability.ComputableDefs

namespace aux_sym_5167.aux_sym_6953

open AuxNs4304

private theorem aux_lem_16730 : AuxStruct14 id 0 fun g : ℕ => g :=
  .aux_sym_363 .id fun _ => le_rfl

private theorem aux_lem_2745 {c : ℕ} (hc : c ≤ 99) : AuxStruct14 id 1 fun g : ℕ => g + c :=
  aux_lem_16730.add (.const hc)

private theorem aux_lem_8740 {c : ℕ} (hc : c ≤ 99) : AuxStruct14 id 1 fun g : ℕ => c ^ g :=
  (AuxStruct14.const hc).pow aux_lem_16730

private theorem aux_lem_9995 : AuxStruct14 id 3 aux_sym_5756 :=
  show AuxStruct14 id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((AuxStruct14.const (c := 2) (by decide)).pow (aux_lem_2745 (by decide))).mul
      (aux_lem_2745 (by decide)).aux_decl_18

private theorem aux_lem_13293 : AuxStruct14 id 4 fun g => auxDef_1742 g 2 :=
  show AuxStruct14 id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((aux_lem_2745 (by decide)).mono (by decide)).mul
      (((aux_lem_2745 (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (aux_lem_16730.mono (by decide)))

private theorem aux_lem_33175 : AuxStruct14 id 9 fun g => auxDef_10764 g 2 := by
  have e := aux_lem_13293
  have p : AuxStruct14 id 5 fun g => (g + 2) ^ auxDef_1742 g 2 :=
    ((aux_lem_2745 (by decide)).mono (by decide)).pow e
  have q : AuxStruct14 id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (aux_lem_8740 (by decide)).mul (aux_lem_8740 (by decide))
  change AuxStruct14 id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ auxDef_1742 g 2 *
    ((g + 2) ^ auxDef_1742 g 2 + auxDef_1742 g 2)) + auxDef_1742 g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem aux_lem_30911 : AuxStruct14 id 12 auxDef_8533 :=
  show AuxStruct14 id 12 fun g => 2 * ((4 ^ g + 1) * auxDef_10764 g 2).factorial from
    (AuxStruct14.const (by decide)).mul
      (((((aux_lem_8740 (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        aux_lem_33175).aux_decl_18)

private theorem aux_lem_4046 : AuxStruct14 id 13 aux_sym_408 :=
  show AuxStruct14 id 13 fun g => aux_sym_5756 g * auxDef_8533 g from
    (aux_lem_9995.mono (by decide)).mul aux_lem_30911

theorem aux_lem_20569 : auxDef_11032 := fun g =>
  (aux_lem_4046.aux_le_lem_7631 (by decide) g).trans (ack_mono_left _ (by decide))

end aux_sym_5167.aux_sym_6953
