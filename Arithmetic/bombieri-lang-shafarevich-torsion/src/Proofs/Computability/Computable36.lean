import Proofs.General.AuxLemmas463
import Proofs.General.AuxLemmas54

namespace AuxNs4304

private theorem aux_lem_30345 : AuxStruct14 id 4 auxDef_7617 :=
  have h : AuxStruct14 id 0 fun g : ℕ => g := .aux_sym_363 .id fun _ => le_rfl
  have h₁ := h.add (.const (c := 1) (by decide))
  .mul (h₁.mono (by decide)) (.pow (h₁.mul (.const (by decide))) (h.mono (by decide)))

private theorem aux_lem_19345 :
    AuxStruct14 (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) 1 fun x => auxDef_2937 x.1 x.2.1 x.2.2 :=
  .mul (.aux_sym_363 (aux_sym_9224.aux_sym_7783.aux_decl_90 .snd) fun _ => by omega) (.aux_sym_363 (aux_sym_9224.aux_sym_7783.snd .snd) fun _ => by omega)

theorem computable_lem_776 : Computable auxDef_7617 ∧ (Computable fun x : ℕ × ℕ × ℕ => auxDef_2937 x.1 x.2.1 x.2.2) ∧
    Computable auxDef_7943 ∧ Computable₂ auxDef_13800 :=
  ⟨aux_lem_30345.1, aux_lem_19345.1, aux_lem_6217.1, aux_lem_15572.1⟩

theorem aux_le_lem_1092 {r : ℕ} (hr : 5 ≤ r) : (∀ g, auxDef_7617 g ≤ ack r (g + 5)) ∧
    (∀ g N k, auxDef_2937 g N k ≤ ack r (g + N + k + 5)) ∧ (∀ g, auxDef_7943 g ≤ ack r (g + 5)) ∧
    ∀ g M, auxDef_13800 g M ≤ ack r (g + M + 5) :=
  ⟨fun g => (aux_lem_30345.aux_le_lem_7631 (by decide) g).trans (ack_mono_left _ hr),
    fun g N k => (aux_lem_19345.aux_le_lem_7631 (by decide) (g, N, k)).trans (ack_mono_left _ hr),
    fun g => (aux_lem_6217.aux_le_lem_7631 (by decide) g).trans (ack_mono_left _ hr),
    fun g M => (aux_lem_15572.aux_le_lem_7631 (by decide) (g, M)).trans (ack_mono_left _ hr)⟩

end AuxNs4304
