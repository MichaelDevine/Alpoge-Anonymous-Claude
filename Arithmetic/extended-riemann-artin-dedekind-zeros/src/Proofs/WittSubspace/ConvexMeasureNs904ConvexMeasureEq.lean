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

namespace WittSubspaceNs432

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

end WittSubspaceNs432

open WittSubspaceNs432

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem witt_subspace_prop_lem_424 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {a a' : Fin (r + 1) → ℕ → ℝ≥0} (ha : IsConvexMeasureEqZeroPred4 (m + 1) a) (ha' : IsConvexMeasureEqZeroPred4 (m + 1) a') (h_step_hyp_21212 : IsConvexMeasureLePred148 p (convexMeasureDef_830 a' U))
    {η η' : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ a η)
    (val_fld_128 : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ a' η')
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1))} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {g g' : convexMeasureDef_312} {v₀ h_step_hyp_40932 : ℤ}
    (hg : convex_measure_eq_lem_1760 g (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) = fun ω => sumDef_528 (v₀ : ZMod (p ^ (m + 1))) (Z ω))
    (hg' : convex_measure_eq_lem_1760 g' (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) = fun ω => sumDef_528 (h_step_hyp_40932 : ZMod (p ^ (m + 1))) (Z ω)) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (-(v₀ : AlgClosureLoc6 p))) (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η))
             (ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (-(h_step_hyp_40932 : AlgClosureLoc6 p))) (ConvexMeasureNs1422.hom (W.act.hom g') (W.prop_fld_1460 g' Unit) η')) =
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 a U) (convexMeasureDef_830 a' U) := by
  have hunif := WittSubspaceNs432.convex_measure_eq_of_zmod_lem_488 (p := p) (m := m) (r := r) ι
  have hZ' : MatrixLinearNs1134 fun ω α => (fun (α : Fin (r + 1)) ω => Z ω α) α ω := IsConvexMeasureExistsPred82
  have polynomial_rings_le_lem_644 : ∀ v : ℤ, MatrixLinearNs1134 fun ω α => ∑ β, ((matrixDef_820 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
      (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
    intro v
    have e : (fun ω α => ∑ β, ((matrixDef_820 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
        (fun (α : Fin (r + 1)) ω => Z ω α) β ω) = fun ω => sumDef_528 (v : ZMod (p ^ (m + 1))) (Z ω) := by
      funext ω α
      exact (WittSubspaceNs432.sum_zmod_eq_lem_10 v (Z ω) α).symm
    rw [e]
    exact MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _
  have key : ∀ {b : Fin (r + 1) → ℕ → ℝ≥0} {ζ : CurveReduction p W.M}, WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ b ζ →
      ∀ {k : convexMeasureDef_312} {v : ℤ}, convex_measure_eq_lem_1760 k (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) =
        (fun ω => sumDef_528 (v : ZMod (p ^ (m + 1))) (Z ω)) →
      ∀ t : AlgClosureLoc6 p, t + -(v : AlgClosureLoc6 p) ≠ 0 → t + -(v : AlgClosureLoc6 p) ≠ 1 →
      (ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (-(v : AlgClosureLoc6 p))) (ConvexMeasureNs1422.hom (W.act.hom k) (W.prop_fld_1460 k Unit) ζ)).convex_measure_eq_lem_120 (t : OnePoint (AlgClosureLoc6 p)) =
        ξ (fun (α : Fin (r + 1)) ω => Z ω α)
          (matrixDef_820 r (WittVector.teichmuller p (t + -(v : AlgClosureLoc6 p)) + ((v : ℤ) : WittSubspaceNs46 p))) (convexMeasureDef_4 (m + 1) b) := by
    intro b ζ hζ k v hk t h_step_hyp_11710 hne1
    have hL : (fun α => convex_measure_eq_lem_1760 k (IsCardAbsSumLePred2 (m := m) ι r α)) =
        fun α ω => ∑ β, ((matrixDef_820 r v α β : ℤ) : ZMod (p ^ (m + 1))) * (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
      funext α ω
      have h1 := congrFun (congrFun hk ω) α
      exact h1.trans (WittSubspaceNs432.sum_zmod_eq_lem_10 v (Z ω) α)
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_1338, WittSubspaceNs432.witt_subspace_eq_lem_3300, ConvexMeasureNs1422.matrix_eq_lem_2718]
    have e1 := hζ.fib (Units.mk0 (t + -(v : AlgClosureLoc6 p)) h_step_hyp_11710) hne1
    simp only [Units.val_mk0] at e1
    rw [e1]
    change k • ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (WittVector.teichmuller p (t + -(v : AlgClosureLoc6 p)))) (convexMeasureDef_4 (m + 1) b) = _
    rw [hξ.2.zmod_eq_lem_226 _ _ _ _ hunif (WittSubspaceNs432.witt_matrix_eq_lem_6 _), hL,
      hξ.2.pull (fun (α : Fin (r + 1)) ω => Z ω α) (matrixDef_820 r v)
        (matrixDef_820 r (WittVector.teichmuller p (t + -(v : AlgClosureLoc6 p)))) _ hZ' (polynomial_rings_le_lem_644 v) (WittSubspaceNs432.witt_matrix_eq_lem_6 _),
      WittSubspaceNs432.matrix_prime_sum_eq_lem, matrix_eq_lem_2174]
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in Filter.cofinite,
      tensorLiouvilleDef_126 ((ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (-(v₀ : AlgClosureLoc6 p))) (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η)).convex_measure_eq_lem_120 s)
        ((ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (-(h_step_hyp_40932 : AlgClosureLoc6 p))) (ConvexMeasureNs1422.hom (W.act.hom g') (W.prop_fld_1460 g' Unit) η')).convex_measure_eq_lem_120 s) =
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 a U) (convexMeasureDef_830 a' U) := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((v₀ : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
      (((v₀ : AlgClosureLoc6 p) + 1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((h_step_hyp_40932 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
      (((h_step_hyp_40932 : AlgClosureLoc6 p) + 1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} : Set (OnePoint (AlgClosureLoc6 p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := hmem
      apply hs
      have a0 : t + -(v₀ : AlgClosureLoc6 p) ≠ 0 := fun h => n0 (by rw [show t = (v₀ : AlgClosureLoc6 p) by linear_combination h])
      have a1 : t + -(v₀ : AlgClosureLoc6 p) ≠ 1 := fun h => n1 (by rw [show t = (v₀ : AlgClosureLoc6 p) + 1 by linear_combination h])
      have matrix_linear_eq_lem_4104 : t + -(h_step_hyp_40932 : AlgClosureLoc6 p) ≠ 0 := fun h => polynomial_rings_not_lem_24 (by rw [show t = (h_step_hyp_40932 : AlgClosureLoc6 p) by linear_combination h])
      have mvpoly_poly_eq_lem_1986 : t + -(h_step_hyp_40932 : AlgClosureLoc6 p) ≠ 1 := fun h => convexMeasureDef_106 (by rw [show t = (h_step_hyp_40932 : AlgClosureLoc6 p) + 1 by linear_combination h])
      have hx : (WittVector.teichmuller p (t + -(h_step_hyp_40932 : AlgClosureLoc6 p)) + ((h_step_hyp_40932 : ℤ) : WittSubspaceNs46 p)).coeff 0 =
          (WittVector.teichmuller p (t + -(v₀ : AlgClosureLoc6 p)) + ((v₀ : ℤ) : WittSubspaceNs46 p)).coeff 0 := by
        rw [WittSubspaceNs432.witt_teichmuller_coeff_eq_lem_8, WittSubspaceNs432.witt_teichmuller_coeff_eq_lem_8, neg_add_cancel_right, neg_add_cancel_right]
      rw [key hη hg t a0 a1, key val_fld_128 hg' t matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986, convex_measure_eq_of_coeff_lem S hU hUI ok hξ ha' h_step_hyp_21212 hZ' hx]
      exact convex_measure_eq_lem_1112 S hU hUI ok hξ ha ha' hZ' _
  refine tendsto_nhds_unique (ConvexMeasureNs1422.tendsto_eq_lem_522 _ _) ?_
  exact tendsto_const_nhds.congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => hs.symm)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
