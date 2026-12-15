module
public import Foundations.TensorSpectrum.AbelianHeightsLePart2

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma CoreArithmeticNs2392.convexMeasureDef_16 {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : CoreArithmeticNs2392 P r F :=
  ⟨t ∘ (Fintype.equivFinOfCardEq hr).symm, fun _ => h _,
    hF.trans (Equiv.sum_comp _ t).symm⟩
lemma CoreArithmeticNs2392.add {r s F G} (h : CoreArithmeticNs2392 P r F) (h' : CoreArithmeticNs2392 P s G) : CoreArithmeticNs2392 P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact CoreArithmeticNs2392.convexMeasureDef_16 (Sum.elim t u) (Sum.rec ht hu) (by simp)
    (Fintype.sum_sum_type (Sum.elim t u)).symm
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : PlacedSiteTensor K V → ℝ}

end TensorSpectrum
