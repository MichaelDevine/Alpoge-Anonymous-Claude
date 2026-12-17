module

public import Proofs.Finset.FinsetCardSum36

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open W (F)
noncomputable section

def aux_sym_1505.aux_sym_60 [V : Val] (f : aux_sym_1505) (φ : aux_sym_6599 → F → F) : aux_sym_1505 :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma aux_sym_1505.aux_lem_20678 [V : Val] (f : aux_sym_1505) (φ : aux_sym_6599 → F → F) (v : aux_sym_6599 → F) :
    (f.aux_sym_60 φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma aux_sym_1505.aux_lem_477 {V V' : Val} (h : V.Le V') (f : @aux_sym_1505 V) :
    ∃ (f' : @aux_sym_1505 V') (r : @aux_sym_6599 V' → @aux_sym_6599 V), ∀ v, @aux_sym_1505.ev V' f' (fun t => v (r t)) = @aux_sym_1505.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, h_step_18435, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [aux_sym_1505.ev, Sum.elim_inl, Sum.elim_inr, h_step_18435, hφ, e.injective.extend_apply]

lemma Val.aux_lem_8733 (V : Val) : Val.aux_sym_209.Le V := fun t => t.elim

end
end aux_sym_4249.AuxNs385
