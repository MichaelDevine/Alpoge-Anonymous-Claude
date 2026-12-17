module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetNs2
open Finset
open scoped Classical

variable {Ω₁ Ω₂ h_step_14797 γ : Type}

def aux_decl_98 (x : (Ω₁ × Ω₂ × h_step_14797) × (Ω₁ × Ω₂ × h_step_14797)) : (Ω₁ × Ω₂ × h_step_14797) × (Ω₁ × Ω₂ × h_step_14797) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))

theorem aux_eq_lem_11485 (x : (Ω₁ × Ω₂ × h_step_14797) × (Ω₁ × Ω₂ × h_step_14797)) : aux_decl_98 (aux_decl_98 x) = x := rfl

theorem of_finset_lem_108 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_step_14797) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × h_step_14797) × (Ω₁ × Ω₂ × h_step_14797) → Prop) :
    ((aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_decl_2 fun ω => W (ω.1, ω.2.1)).aux_sym_10912 (fun x => E (aux_decl_98 x)) =
      ((aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_decl_2 fun ω => W (ω.1, ω.2.1)).aux_sym_10912 E := by
  unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_2
  refine sum_nbij' aux_decl_98 aux_decl_98 ?_ ?_ (fun x _ => aux_eq_lem_11485 x) (fun x _ => aux_eq_lem_11485 x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, aux_sym_4778.aux_sym_250, aux_decl_98] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, aux_sym_4778.aux_sym_250, aux_decl_98] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [aux_decl_98, aux_sym_4778.aux_sym_250, hx.1.2]

end AuxNs3019.AuxNs6261.FinsetNs2
