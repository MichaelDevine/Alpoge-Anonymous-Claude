import Proofs.CombinatoricsGraph.CoreArithmeticNs3740CombinatoricsGraphMem
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric
theorem convex_measure_eq_lem_1698 : IsMatrixLinearEqPred292 := by
  intro h_le_hyp_3118 val_fld_2508 h_step_hyp_44724 n
  obtain ⟨c₀, hc₀, hN⟩ := val_fld_2508 n
  set MatrixLinearNs730 : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈MatrixLinearNs730⌉₊, by omega, ?_⟩
  apply combinatorics_graph_prop_lem_1386 h_le_hyp_3118 h_step_hyp_44724 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil MatrixLinearNs730
  have h2 : ((⌈MatrixLinearNs730⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈MatrixLinearNs730⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith
end PureShimura.CoreArithmeticNs3740
