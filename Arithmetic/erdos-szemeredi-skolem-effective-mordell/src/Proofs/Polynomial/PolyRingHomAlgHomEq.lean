import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs2092.K

open Complex ComplexConjugate
open AuxNs1944
variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
namespace AuxNs378

theorem aux_lem_425 (ι : aux_sym_4014 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ aux_sym_4014))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end AuxNs378

open AuxNs378
end AuxNs2092.K
