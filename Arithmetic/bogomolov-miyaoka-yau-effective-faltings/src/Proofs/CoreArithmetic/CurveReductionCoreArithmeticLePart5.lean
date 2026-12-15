module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart10
public import Proofs.CoreArithmetic.CurveReductionNatDegNe
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart10
public import Proofs.CombinatoricsGraph.CurveReductionDivisionCoeffNatDeg
import all Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart10

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
  {i b : ℕ}
include hG

theorem ArtinGaloisNs1328.CoreArithmeticNs3446.core_arithmetic_le_lem_5804 {κ : Type} {L : ArtinGaloisNs1328 κ F} (hL : L.CoreArithmeticNs3446 (coreArithmeticDef_1356 F J) (G^[i] b))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h_coeff_eq_hyp_48 : L.ArtinGaloisNs664 n m) {x y : K} (hxy : ArtinGaloisNs1122 x y L.G)
    {η : Frame F K} (hη : η.T = L.artinGaloisDef_50 x) {u : K} (hu : CombinatoricsGraphNs782 F J x y (G^[i] b) u)
    (hreg : η.LinearRecurrenceNs u) : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (η.artinGaloisDef_116 u) ≤ G^[i + 120] b := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, hPQ⟩ := hu
  have h_ne_zero_hyp_784 : n ≤ G^[i] b := by
    rw [← h_coeff_eq_hyp_48.val_fld_782.coeff_nat_deg_eq_lem]
    exact (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hL.mvpolyPolyDef_636
  have h_le_hyp_4308 : m ≤ G^[i] b := by
    rw [← h_coeff_eq_hyp_48.val_fld_1472.coeff_nat_deg_eq_lem]
    exact (coreArithmeticDef_1356 F J).nat_deg_abs_le_lem_2 hG hL.poly
  obtain ⟨U, D, hU, hD, hdvd, hD0⟩ := (coreArithmeticDef_1356 F J).core_arithmetic_exists_lem_730 hG hn hm h_coeff_eq_hyp_48.val_fld_782 h_coeff_eq_hyp_48.val_fld_1472 h_coeff_eq_hyp_48.unit
    h_ne_zero_hyp_784 h_le_hyp_4308 hL.mvpolyPolyDef_636 hQ hL.poly hL.centre hL.radius hL.coreArithmeticDef_2306
  have hxy' : ArtinGaloisNs1122 x y (L.G.map (mapRingHom (RingHom.id F))) := by simpa using hxy
  have h_eq_hyp_802 : aevalAeval x y (Q.map (mapRingHom (RingHom.id F))) ≠ 0 := by simpa using h_ne_zero_hyp_604
  have h_finrank_ne_zero_hyp_2 : D ≠ 0 := by simpa using hD0 F K (RingHom.id F) x y hxy' h_eq_hyp_802
  have h_le_hyp_15030 : aevalAeval x y (U * Q) = aeval (L.artinGaloisDef_50 x) D := by
    obtain ⟨W, hW⟩ := hdvd
    have h := congrArg (aevalAeval x y) hW
    rw [map_sub, map_mul, map_mul, hxy.aeval_eq_zero, zero_mul, aevalAeval_C, sub_eq_zero] at h
    rw [map_mul, h, ArtinGaloisNs1328.artinGaloisDef_50, ArtinGaloisNs1328.mvpolyPolyDef_630, aeval_comp]
  have hmul : aeval η.T D * u = aevalAeval x y (P * U) := by
    rw [hη, ← h_le_hyp_15030, map_mul, map_mul, ← hPQ]
    ring
  have matrix_linear_mem_lem_1702 := Frame.artin_galois_eq_lem_1204 hreg D
  rw [hmul, artin_galois_eq_lem_10040 h_coeff_eq_hyp_48 hn hm hxy _ hη] at matrix_linear_mem_lem_1702
  have h_eq_hyp_6392 : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (P * U) ≤ G^[i + 51] b :=
    (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up hP (by omega)) hU
  have hT : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (IsArtinGaloisLtPred10 n m L.G L.π (P * U)) ≤ G^[i + 77] b :=
    (coreArithmeticDef_1356 F J).combinatorics_graph_le_lem_1268 hG (hG.up h_ne_zero_hyp_784 (by omega)) (hG.up h_le_hyp_4308 (by omega))
      (hG.up hL.mvpolyPolyDef_636 (by omega)) (hG.up hL.poly (by omega)) h_eq_hyp_6392
  have matrixLinearDef_1242 : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (C L.ρ * X + C L.b) ≤ G^[i + 3] b :=
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.log_le_lem_14 hG
      ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4586 hG hL.radius) (by omega))
        ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4300 hG))
      (hG.up ((coreArithmeticDef_1356 F J).core_arithmetic_le_lem_4586 hG hL.centre) (by omega))
  have hcomp : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size ((IsArtinGaloisLtPred10 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) ≤
      G^[i + 81] b :=
    (coreArithmeticDef_1356 F J).sum_eq_lem_1878 hG hT (hG.up matrixLinearDef_1242 (by omega))
  exact hG.up (core_arithmetic_le_lem_3066 hG h_finrank_ne_zero_hyp_2 (by rw [mul_comm]; exact matrix_linear_mem_lem_1702.symm) hcomp
    (hG.up hD (by omega))) (by omega)

end Arithmetic2.CurveReduction
