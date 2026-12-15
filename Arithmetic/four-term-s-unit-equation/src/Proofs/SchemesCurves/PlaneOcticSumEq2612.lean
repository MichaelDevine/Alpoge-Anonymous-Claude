import Proofs.AbelianHeights.WittSubspaceNs66LogHeightFinrank
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

namespace Arithmetic2.PlaneOctic
open Corollaries

theorem sum_eq_lem_2612 : CoreArithmeticNs2126 := WittSubspaceNs66.log_height_discr_finrank_le_lem

theorem contradiction_of_plaquette_and_expander_routing : PlaquetteModels := fun _ _ _ N h7 h_dvd_hyp_98 c x p => WittSubspaceNs66.prime_spectrum_log_height_discr_exists_lem_4 N h7 h_dvd_hyp_98 c x p

theorem low : AbelianHeightsNs112 := fun k L _ _ _ _ _ h g => WittSubspaceNs66.artin_galois_eq_lem_2352 k L h g (CoreArithmeticNs862.ArtinGaloisNs1852.polynomial_rings_nonempty_lem_12 h)

theorem ideal_det_eq_lem_2 : ArtinGaloisNs304.ArtinGaloisNs490 :=
  WittSubspaceNs66.nat_deg_eq_lem_210 (Curves.matrix_linear_eq_lem_8142 Curves.artin_galois_eq_lem_1848 Curves.matrix_linear_eq_lem_88 (Curves.matrix_linear_eq_lem_11852 Curves.matrix_linear_eq_lem_88)).1

theorem schemes_curves_eq_lem_2970 : AbelianHeightsStruct72 := by
  intro k L _ _ _ _ h
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨B, -⟩ := Curves.artin_galois_eq_lem_1848 k L h t ht
  obtain ⟨-, h1, -, -, h2⟩ := Curves.matrix_linear_eq_lem_11852 Curves.matrix_linear_eq_lem_88 k L B
  let φ := (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D k L B.t)).restrictScalars k
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.s)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span k (Set.range B.s)).map φ) fun ω hω => ?_
  obtain ⟨s, rfl⟩ := h2.2 ω
  exact ⟨s, h1 s hω, rfl⟩

end Arithmetic2.PlaneOctic
