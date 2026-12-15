module
public import Proofs.MatrixLinear.AbelianHeightsSubmoduleAbsExistsPart2
public import Proofs.ArtinGalois.AbelianHeightsDescentArtinGalois138
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

theorem core_arithmetic_eq_lem_8096 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) : IsMatrixLinearEqPred200 g M :=
  ⟨matrix_linear_lt_lem_54 hL, matrix_linear_prop_lem_2364 hL, matrix_linear_eq_lem_878 g M,
    artin_galois_prop_lem_2254 hL, artin_galois_eq_lem_5378 hL.nat_deg_exists_lem_2⟩

theorem core_arithmetic_eq_lem_24528 (h : IsMatrixLinearExistsPred10) : IsMatrixLinearExistsPred362 := by
  intro g
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM hle h4 => core_arithmetic_eq_lem_8096 (h_step_hyp_8892 M hle hM h4)⟩

end Arithmetic2.AbelianHeights
