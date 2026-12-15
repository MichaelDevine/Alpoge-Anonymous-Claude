import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.MatrixLinear.CoreArithmeticNs3826LeSubmodule6
set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs3826
open Set

theorem val_iff_lem_104 {K ι : Type} [Field K] [Fintype ι] {b : ι → K} {O : ValuationSubring K} {γ : O.ValueGroup} : UniformBounds.ht b O ≤ γ ↔ 1 ≤ γ ∧ ∀ i, O.valuation (b i) ≤ γ :=
  max_le_iff.trans (and_congr_right' (Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩))

theorem core_arithmetic_eq_lem_22208 : UniformPoints2.IsPolynomialRingsExistsPred142 := by
  intro k K _ _ _ _ ι _ ξ
  obtain ⟨n, l, y, a1, a2, a3⟩ := val_le_of_submodule_card_lem (k := k) ξ
  refine ⟨n, l, y, a1, a2, fun O hO => ?_, fun i => int _ _ fun O h => (O.valuation_le_one_iff _).1 (a3 O (fun a => h _ (Subalgebra.algebraMap_mem _ a)) 1 le_rfl
    (fun j => (O.valuation_le_one_iff _).2 (h _ (Algebra.subset_adjoin ⟨j, rfl⟩))) i)⟩
  have mvpoly_poly_eq_lem_1986 := (val_iff_lem_104 (b := ξ) (O := O)).1 le_rfl
  have polynomial_rings_eq_lem_4406 := (val_iff_lem_104 (b := y) (O := O)).1 le_rfl
  exact le_antisymm (val_iff_lem_104.2 ⟨polynomial_rings_eq_lem_4406.1, a3 O hO _ polynomial_rings_eq_lem_4406.1 polynomial_rings_eq_lem_4406.2⟩) (val_iff_lem_104.2 ⟨mvpoly_poly_eq_lem_1986.1, fun j => val_le_of_submodule_lem_6 O hO mvpoly_poly_eq_lem_1986.2 (a2 j)⟩)

end UniformPoints2.CoreArithmeticNs3826
