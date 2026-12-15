module
public import Foundations.TensorSpectrum.AbelianHeightsLe

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma CoreArithmeticNs2392.convexMeasureDef_16 {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : CoreArithmeticNs2392 P r F :=
  ⟨fun i => t ((Fintype.equivFinOfCardEq hr).symm i), fun _ => h _, by
    rw [hF, Equiv.sum_comp]⟩
lemma CoreArithmeticNs2392.add {r s F G} (h : CoreArithmeticNs2392 P r F) (h' : CoreArithmeticNs2392 P s G) : CoreArithmeticNs2392 P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h; obtain ⟨u, hu, rfl⟩ := h'
  exact CoreArithmeticNs2392.convexMeasureDef_16 (Sum.elim t u) (by rintro (i | i); exacts [ht i, hu i]) (by simp) (by simp)
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : PlacedSiteTensor K V → ℝ}

end TensorSpectrum
