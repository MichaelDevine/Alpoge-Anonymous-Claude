module
public import Proofs.MvPolynomial.MvpolyPolyMatrix126
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma aux_lem_26031 : MDiff aux_sym_10519 :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem complex_eq_lem_551 :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ AuxNs6518 1 1 aux_sym_10519 (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.complex_eq_lem_59
  refine ⟨c, hc0, aux_lem_26031, fun τ => ?_⟩
  simpa [aux_sym_10519, ModularForm.aux_sym_7873] using hc τ

end AuxNs3019
