module
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs1396MatrixLinearExists
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

namespace WittSubspaceNs1052

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem convex_measure_eq_of_zmod_lem_488 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
  have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
      fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [IsCardAbsSumLePred2]
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

omit [NeZero p] in
theorem witt_matrix_eq_lem_6 (x : WittSubspaceNs46 p) : IsFrame (matrixDef_820 r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (matrixDef_820 r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, poly_matrix_det_eq_lem, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem matrix_prime_sum_eq_lem (v : ℤ) : (matrixDef_820 r v).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixDef_820 r (v : WittSubspaceNs46 p) := by
  ext i l
  simp [matrixDef_820, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem sum_zmod_eq_lem_10 {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    sumDef_528 (v : ZMod (p ^ n)) Z α = ∑ β, ((matrixDef_820 r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820]

omit [NeZero p] in
theorem witt_teichmuller_coeff_eq_lem_8 (s : AlgClosureLoc6 p) (v : ℤ) :
    (WittVector.teichmuller p s + ((v : ℤ) : WittSubspaceNs46 p)).coeff 0 =
      (WittVector.teichmuller p (s + (v : AlgClosureLoc6 p))).coeff 0 := by
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  congr 1
  exact map_intCast (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p)) v

omit [NeZero p] in
theorem witt_subspace_eq_lem_3300 [DecidableEq (AlgClosureLoc6 p)] (v s : AlgClosureLoc6 p) :
    matrixDetDef_14 v • (s : OnePoint (AlgClosureLoc6 p)) = ((s + v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [matrixDetDef_14, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end WittSubspaceNs1052

open WittSubspaceNs1052

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem witt_subspace_prop_lem_1028 (hic : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U)) (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {η : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) {g : convexMeasureDef_312} {v : ℤ}
    (hg : convex_measure_eq_lem_1760 g (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) = fun ω => sumDef_528 (v : ZMod (p ^ (m + 1))) ((fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) ω)) :
    ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η = ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (v : AlgClosureLoc6 p)) η := by
  have hunif := convex_measure_eq_of_zmod_lem_488 (p := p) (m := m) (r := r) ι
  have e : (fun ω α => ∑ β, ((matrixDef_820 r v α β : ℤ) : ZMod (p ^ (m + 1))) * IsCardAbsSumLePred2 (m := m) ι r β ω) =
      fun ω => sumDef_528 (v : ZMod (p ^ (m + 1))) (fun α => IsCardAbsSumLePred2 (m := m) ι r α ω) := by
    funext ω α
    rw [sum_zmod_eq_lem_10]
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 fun ω α => ∑ β, ((matrixDef_820 r v α β : ℤ) : ZMod (p ^ (m + 1))) * IsCardAbsSumLePred2 (m := m) ι r β ω := by
    rw [e]
    exact MatrixLinearNs532.zmod_eq_lem_1144 hunif _
  have hL : (fun α => convex_measure_eq_lem_1760 g (IsCardAbsSumLePred2 (m := m) ι r α)) =
      fun α ω => ∑ β, ((matrixDef_820 r v α β : ℤ) : ZMod (p ^ (m + 1))) * IsCardAbsSumLePred2 (m := m) ι r β ω := by
    funext α ω
    have h1 := congrFun (congrFun hg ω) α
    exact h1.trans (congrFun (congrFun e ω) α).symm
  have key : ∀ s : AlgClosureLoc6 p, s ≠ 0 → s ≠ 1 → s + (v : AlgClosureLoc6 p) ≠ 0 → s + (v : AlgClosureLoc6 p) ≠ 1 →
      (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η).convex_measure_eq_lem_120 (s : OnePoint (AlgClosureLoc6 p)) =
        (ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (v : AlgClosureLoc6 p)) η).convex_measure_eq_lem_120 (s : OnePoint (AlgClosureLoc6 p)) := by
    intro s h0 h1 h_deriv_hyp_28 h_eq_hyp_8490
    rw [ConvexMeasureNs1422.matrix_eq_lem_2718, ConvexMeasureNs1422.convex_measure_eq_lem_1338, witt_subspace_eq_lem_3300]
    have e1 := hη.fib (Units.mk0 s h0) h1
    have e2 := hη.fib (Units.mk0 (s + (v : AlgClosureLoc6 p)) h_deriv_hyp_28) h_eq_hyp_8490
    simp only [Units.val_mk0] at e1 e2
    rw [e1, e2]
    change g • ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (WittVector.teichmuller p s)) (convexMeasureDef_4 (m + 1) c) = _
    rw [hξ.2.zmod_eq_lem_226 _ _ _ _ hunif (witt_matrix_eq_lem_6 _), hL,
      hξ.2.pull (IsCardAbsSumLePred2 ι r) (matrixDef_820 r v) (matrixDef_820 r (WittVector.teichmuller p s)) _ hunif polynomial_rings_le_lem_644 (witt_matrix_eq_lem_6 _),
      matrix_prime_sum_eq_lem, matrix_eq_lem_2174]
    exact convex_measure_eq_of_coeff_lem S hU hUI ok hξ hc hic hunif (witt_teichmuller_coeff_eq_lem_8 s v)
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  set h_eq_hyp_4026 := ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η with h_eq_hyp_4992
  set h_step_hyp_150 := ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (v : AlgClosureLoc6 p)) η with h_step_hyp_56478
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in Filter.cofinite, h_eq_hyp_4026.convex_measure_eq_lem_120 s = h_step_hyp_150.convex_measure_eq_lem_120 s := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
      ((-(v : AlgClosureLoc6 p) : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 - (v : AlgClosureLoc6 p) : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} :
        Set (OnePoint (AlgClosureLoc6 p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := hmem
      refine hs (key t (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])) (fun h => polynomial_rings_not_lem_24 ?_) (fun h => convexMeasureDef_106 ?_))
      · rw [eq_neg_of_add_eq_zero_left h]
      · rw [eq_sub_of_add_eq h]
  have h_step_hyp_13094 : tensorLiouvilleDef_126 h_eq_hyp_4026 h_step_hyp_150 = tensorLiouvilleDef_126 h_eq_hyp_4026 h_eq_hyp_4026 :=
    tendsto_nhds_unique (ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := h_eq_hyp_4026) (η := h_step_hyp_150))
      ((ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := h_eq_hyp_4026) (η := h_eq_hyp_4026)).congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => by
        show tensorLiouvilleDef_126 (h_eq_hyp_4026.convex_measure_eq_lem_120 s) (h_eq_hyp_4026.convex_measure_eq_lem_120 s) = tensorLiouvilleDef_126 (h_eq_hyp_4026.convex_measure_eq_lem_120 s) (h_step_hyp_150.convex_measure_eq_lem_120 s)
        rw [hs]))
  have h_step_hyp_13280 : tensorLiouvilleDef_126 h_eq_hyp_4026 h_step_hyp_150 = tensorLiouvilleDef_126 h_step_hyp_150 h_step_hyp_150 :=
    tendsto_nhds_unique (ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := h_eq_hyp_4026) (η := h_step_hyp_150))
      ((ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := h_step_hyp_150) (η := h_step_hyp_150)).congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => by
        show tensorLiouvilleDef_126 (h_step_hyp_150.convex_measure_eq_lem_120 s) (h_step_hyp_150.convex_measure_eq_lem_120 s) = tensorLiouvilleDef_126 (h_eq_hyp_4026.convex_measure_eq_lem_120 s) (h_step_hyp_150.convex_measure_eq_lem_120 s)
        rw [hs]))
  have hd : dist h_eq_hyp_4026 h_step_hyp_150 ^ 2 = 0 := by
    rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]
    linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
