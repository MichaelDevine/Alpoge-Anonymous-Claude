import Proofs.General.AuxLemmas385
import Proofs.Computability.ComputableDefs

namespace AuxNs4304

open AuxNs2315

variable {α : Type} [Primcodable α] {s x y : α → ℕ} {i : ℕ}

private theorem AuxStruct14.aux_decl_373 (hx : AuxStruct14 s i x) : (AuxStruct14 s (i + 4) fun a => auxDef_7943 (x a)) ∧
    (AuxStruct14 s (i + 8) fun a => aux_decl_865 (x a)) ∧ AuxStruct14 s (i + 14) fun a => aux_decl_676 (x a) := by
  unfold auxDef_7943 aux_sym_5756 aux_decl_676 auxDef_787 aux_decl_865
  refine ⟨?_, ?_, ?_⟩ <;>
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | with_reducible first | apply AuxStruct14.add | apply AuxStruct14.mul | apply AuxStruct14.pow | apply AuxStruct14.aux_decl_18

private theorem AuxStruct14.aux_decl_772 (hx : AuxStruct14 s i x) (hy : AuxStruct14 s i y) :
    AuxStruct14 s (i + 20) fun a => aux_decl_772 (x a) (y a) := by
  unfold AuxNs4304.aux_decl_772 auxDef_10090
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | with_reducible first | apply AuxStruct14.add | apply AuxStruct14.mul | apply AuxStruct14.pow | apply AuxStruct14.aux_decl_18

private theorem AuxStruct14.aux_decl_556 (hx : AuxStruct14 s i x) (hy : AuxStruct14 s i y) :
    AuxStruct14 s (i + 25) fun a => aux_decl_556 (x a) (y a) := by
  unfold AuxNs4304.aux_decl_556 auxDef_6241
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact (hx.aux_decl_772 hy).mono (by omega)
    | with_reducible first | apply AuxStruct14.add | apply AuxStruct14.mul | apply AuxStruct14.pow

theorem aux_lem_6217 : AuxStruct14 id 4 auxDef_7943 := (AuxStruct14.aux_sym_363 .id fun _ => le_rfl).aux_decl_373.1

theorem aux_lem_15572 : AuxStruct14 (fun p : ℕ × ℕ => p.1 + p.2) 42 fun p => auxDef_13800 p.1 p.2 := by
  have hx : AuxStruct14 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .aux_sym_363 .fst fun _ => le_self_add
  have hy : AuxStruct14 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .aux_sym_363 .snd fun _ => le_add_self
  obtain ⟨-, degree, size⟩ := (hx.aux_decl_556 hy).aux_decl_373
  unfold auxDef_13800 auxDef_423
  generalize aux_decl_556 = B, aux_decl_865 = u, aux_decl_676 = v at degree size ⊢
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | exact degree.mono (by omega)
    | exact size.mono (by omega)
    | with_reducible first | apply AuxStruct14.add | apply AuxStruct14.mul | apply AuxStruct14.pow | apply AuxStruct14.aux_decl_18

end AuxNs4304
