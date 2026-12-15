module

public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEq
import Proofs.WittSubspace.MatrixLinearNs1650ConvexMeasureExists

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ}

private theorem convex_measure_eq_of_zmod_lem_334 {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → ConvexMeasureCellNs8 Ω) (hL : ∀ z, (L z).deriv_norm_integral_le_lem_2 = (L 0).deriv_norm_integral_le_lem_2)
    {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ)
    (IsAbsPropPred42 : ∀ ξ ε, MatrixLinearExpansionNs (convexMeasureDef_274 ((coeffZmodWittDef L D ε)⁻¹ * (coeffZmodWittDef L D ξ)⁻¹ * coeffZmodWittDef L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, MatrixLinearExpansionNs (convexMeasureDef_274 (coeffZmodWittDef L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (WittSubspaceOverNs (fun z => (L z).map h) D c) := by
  obtain ⟨co, artin_galois_eq_zero_lem_818, g, g', polynomialRingsDef_124, artin_galois_exists_of_submodule_lem⟩ := artin_galois_exists_of_card_lem (fun z => (L z).map h) D fun z => congrArg (artin_galois_eq_lem_1890 h) (hL z)
  refine ⟨⟨coeffZmodWittDef _ D, witt_subspace_eq_lem_3034 _ D, co, artin_galois_eq_zero_lem_818, g, g', polynomialRingsDef_124, artin_galois_exists_of_submodule_lem, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (convex_measure_iff_lem_46 h).2 (IsAbsPropPred42 ξ ε)
    have inv : ∀ η, Units.map (convexMeasureDef_478 Φ).toMonoidHom (coeffZmodWittDef L D η)⁻¹ = (coeffZmodWittDef (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (witt_subspace_eq_of_witt_lem_50 L D h η))
    rwa [convex_measure_eq_lem_1438, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, witt_subspace_eq_of_witt_lem_50 L D h] at this
  · have := (convex_measure_iff_lem_46 h).2 (pt z)
    rwa [convex_measure_eq_lem_1438, witt_subspace_eq_of_witt_lem_50 L D h] at this

theorem convex_measure_eventually_lem_132 (hp : p ≠ 2) (X : MatrixLinearNs850 m Ω κ) {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (WittSubspaceOverNs (n := m + 1) (fun z => (X.CombinatoricsGraphNs350 z).map h) D c) := by
  obtain ⟨c₁, IsAbsPropPred42⟩ := X.witt_eq_lem_44 hp
  obtain ⟨c₂, pt⟩ := X.witt_subspace_eq_lem_524 hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [IsAbsPropPred42, pt] with D IsAbsPropPred42 pt
  refine convex_measure_eq_of_zmod_lem_334 X.CombinatoricsGraphNs350 (fun z => (X.witt_eq_of_zmod_lem z).trans (X.witt_eq_of_zmod_lem 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (IsAbsPropPred42 (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end PlacedTensorLiouville.MatrixLinearNs1650
