module
public import Foundations.TripleEqualityIndicatorVariant2

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma AuxNs4075.aux_decl_157 {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : AuxNs4075 P r F :=
  ⟨t ∘ (Fintype.equivFinOfCardEq hr).symm, fun _ => h _,
    hF.trans (Equiv.sum_comp _ t).symm⟩
lemma AuxNs4075.add {r s F G} (h : AuxNs4075 P r F) (h' : AuxNs4075 P s G) : AuxNs4075 P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact AuxNs4075.aux_decl_157 (Sum.elim t u) (Sum.rec ht hu) (by simp)
    (Fintype.sum_sum_type (Sum.elim t u)).symm
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : aux_decl_822 K V → ℝ}

end aux_sym_6343
