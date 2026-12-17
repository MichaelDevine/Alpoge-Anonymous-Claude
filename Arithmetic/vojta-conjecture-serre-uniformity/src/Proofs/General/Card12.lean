module
public import Proofs.NumberField.NumberFieldComputableCard2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Core
open aux_sym_5167

def cardDef_28 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, AuxStruct12 ι κ φ n s k J₀ Q

theorem aux_lem_16365 {aux_sym_5464 : ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) : cardDef_28 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 aux_sym_10106
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 aux_sym_10106
  obtain ⟨J₀, Q, hH⟩ := mem_of_list_lem_4 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end aux_sym_5167.aux_sym_10678.Core
