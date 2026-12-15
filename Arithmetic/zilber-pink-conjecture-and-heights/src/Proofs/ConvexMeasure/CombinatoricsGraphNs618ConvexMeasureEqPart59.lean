module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart53
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_7396 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) : ConvexMeasureNs1910 n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem convex_measure_eq_lem_5692 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) : ConvexMeasureNs1910 n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem convex_measure_le_lem_2710 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using convex_measure_eq_lem_7224 x y x' y

theorem convex_measure_prop_of_disjoint_lem_28 {J J' : Finset CombinatoricsGraphNs16} (hd : Disjoint J J') {z : W.M.F} (hz : ConvexMeasureConeNs26 J' z) :
    FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) (convexMeasureDef_424 W J) z := by
  have htop : ConvexMeasureConeNs26 J (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) := ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)) (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J)
  have hneg : ConvexMeasureConeNs14 (convexMeasureDef_424 W J) := convex_measure_eq_lem_858 (convex_measure_eq_lem_3806 J)
  refine ((disjoint_eq_lem_36 J).polynomial_rings_iff_lem_330 z).2 ?_
  rw [convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z, convex_measure_eq_zero_of_disjoint_lem_2 hd (convex_measure_eq_lem_3042 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)) htop hz, convex_measure_eq_zero_of_disjoint_lem_2 hd hneg (CoreArithmeticConeNs.matrix_linear_eq_lem_10510 J) hz]
  simp

theorem convex_measure_eq_of_disjoint_lem_30 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {x y : W.M.F} (hx : ConvexMeasureConeNs26 I x)
    (hy : ConvexMeasureConeNs26 I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) ⊞₂ (y ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I'))) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂ θ • convexMeasureDef_424 W I' = x ⊞₂ y := by
  have h_mem_hyp_2526 : ConvexMeasureConeNs26 I' (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I')) := ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I')) (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I')
  have hu : ConvexMeasureConeNs26 I' (y ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I')) :=
    (closed_disjoint_abs_exists_lem I').1.box _ hy _ ((closed_disjoint_abs_exists_lem I').1.smul θ _ h_mem_hyp_2526)
  have ho := (disjoint_eq_lem_36 (W := W) I).smul T
  have ho' := (disjoint_eq_lem_36 (W := W) I').smul θ
  have card_le_lem_444 : FilteredRingGrading.WittSubspacePointsNs4 (T • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (T • convexMeasureDef_424 W I) x := (disjoint_eq_lem_36 I).convex_measure_eq_lem_2440 (ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 hx) T
  have det_eq_lem_170 : FilteredRingGrading.WittSubspacePointsNs4 (T • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (T • convexMeasureDef_424 W I) (y ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I')) :=
    (disjoint_eq_lem_36 I).convex_measure_eq_lem_2440 (convex_measure_prop_of_disjoint_lem_28 hd hu) T
  have h_step_hyp_48866 : FilteredRingGrading.WittSubspacePointsNs4 (θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I')) (θ • convexMeasureDef_424 W I') x :=
    (disjoint_eq_lem_36 I').convex_measure_eq_lem_2440 (convex_measure_prop_of_disjoint_lem_28 hd.symm hx) θ
  have ky' : FilteredRingGrading.WittSubspacePointsNs4 (θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I')) (θ • convexMeasureDef_424 W I') y := (disjoint_eq_lem_36 I').convex_measure_eq_lem_2440 (ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 hy) θ
  have h1 : (x ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) ⊞₂ (y ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I')) =
      (x ⊞₂ (y ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I'))) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := by
    rw [convex_measure_eq_lem_5090 (x ⊞₂ _) _, ← ho.convex_measure_eq_lem_1594 det_eq_lem_170 card_le_lem_444, convex_measure_eq_lem_5090 _ x]
  rw [h1, ho.convex_measure_eq_lem_4070 (ho.convex_measure_eq_lem_6714 card_le_lem_444 det_eq_lem_170), ← ho'.convex_measure_eq_lem_1594 h_step_hyp_48866 ky', ho'.convex_measure_eq_lem_4070 (ho'.convex_measure_eq_lem_6714 h_step_hyp_48866 ky')]


theorem convex_measure_eq_of_zmod_lem_252 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, A α 0 μ ≤ T) {Θ witt_fld : Type} [Fintype Θ] [Fintype witt_fld]
    {F F' : towerBound → σ → ZMod (p ^ n)} {Q : towerBound → Θ} {Q' : towerBound → witt_fld} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q'))) :
    (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A (fun o => F o + F' o) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F' Q')) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q) =
      (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q)) ⊞₂
        (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F' Q')) := by
  have h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F Q) := hU.computable_eq_lem_10
  have h_step_hyp_20852 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F' Q') := hU.snd
  have hF : MatrixLinearNs1134 F := h_eq_hyp_1298.computable_eq_lem_10
  have hF' : MatrixLinearNs1134 F' := h_step_hyp_20852.computable_eq_lem_10
  have hQ : MatrixLinearNs1134 Q := h_eq_hyp_1298.snd
  have hQ' : MatrixLinearNs1134 Q' := h_step_hyp_20852.snd
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F F') (mvpoly_poly_eq_lem_28 Q Q')) := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have h_finrank_le_hyp_92 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F F') := hP.computable_eq_lem_10
  have h_step_hyp_3860 : Indep Q (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F F') Q') := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact MatrixLinearNs1134.mvpoly_poly_val_le_lem this
  have h_log_lt_hyp_38 : Indep Q' (mvpoly_poly_eq_lem_28 F F') := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F F') Q) := MatrixLinearNs1134.mvpoly_poly_val_le_lem this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_step_hyp_6036 : IsConvexMeasureEqPred184 F (mvpoly_poly_eq_lem_28 F F') := fun _ _ h => congrArg Prod.fst h
  have h_step_hyp_47388 : IsConvexMeasureEqPred184 F' (mvpoly_poly_eq_lem_28 F F') := fun _ _ h => congrArg Prod.snd h
  have h_step_hyp_31152 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 F F') (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F F') Q') := fun _ _ h => congrArg Prod.fst h
  have h_step_hyp_37288 : IsConvexMeasureEqPred184 Q' (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : IsConvexMeasureEqPred184 (fun o => F o + F' o) (mvpoly_poly_eq_lem_28 F F') := fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(convex_measure_eq_zero_lem_1022 (MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_1298)).1, (convex_measure_eq_zero_lem_1022 (MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_20852)).1, convex_measure_eq_lem_5054, convex_measure_eq_lem_5054]
  have h_step_hyp_53928 : ∀ α, ConvexMeasureNs1910 n (fun i μ => min (A α i μ) θ) := fun α => convex_measure_eq_lem_7396 (hA α) θ
  have h_subset_hyp_110 : ∀ α, ConvexMeasureNs1910 n (fun i μ => A α i μ - θ) := fun α => convex_measure_eq_lem_5692 (hA α) θ
  have h_card_eq_hyp_52 := Cone.convex_measure_eq_of_zmod_lem_298 PolynomialRingsNs2078 hA hT h_finrank_le_hyp_92 (θ := θ)
  set m := Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A (fun o => F o + F' o) with hm
  set c := Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => A α i μ - θ) F' with hl
  have polynomial_rings_iff_lem_218 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F F') m := (Cone.convex_measure_eq_lem_2588 PolynomialRingsNs2078 hA (ConvexMeasureNs1908.convex_measure_eq_lem_792 h_finrank_le_hyp_92)).mono hsum
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F F') c := (Cone.convex_measure_eq_lem_2588 PolynomialRingsNs2078 h_step_hyp_53928 hF).mono h_step_hyp_6036
  have fl : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F F') l := (Cone.convex_measure_eq_lem_2588 PolynomialRingsNs2078 h_subset_hyp_110 hF').mono h_step_hyp_47388
  have h_step_hyp_8894 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F F') (T • IsMvpolyPolyIdealEqZeroPred12 W F) := (ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hF.1) T).mono h_step_hyp_6036
  have h_step_hyp_53904 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F F') (θ • IsMvpolyPolyIdealEqZeroPred12 W F') := (ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hF'.1) θ).mono h_step_hyp_47388
  have sum_le_lem_288 : ConvexMeasureConeNs14 (T • IsMvpolyPolyIdealEqZeroPred12 W Q) := (convex_measure_eq_lem_3042 hQ.1).smul T
  have nb : ConvexMeasureConeNs14 (θ • IsMvpolyPolyIdealEqZeroPred12 W Q') := (convex_measure_eq_lem_3042 hQ'.1).smul θ
  have fa : ConvexMeasureConeNs2 Q (T • IsMvpolyPolyIdealEqZeroPred12 W Q) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hQ.1) T
  have fb : ConvexMeasureConeNs2 Q' (θ • IsMvpolyPolyIdealEqZeroPred12 W Q') := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hQ'.1) θ
  have up : ∀ {x : W.M.F}, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F F') x → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F F') Q') x := fun h => h.mono h_step_hyp_31152
  have h_step_hyp_23202 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F F') Q') (θ • IsMvpolyPolyIdealEqZeroPred12 W Q') := fb.mono h_step_hyp_37288
  have L1 : m ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 W F' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W Q') = θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (m ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F') := by
    rw [convex_measure_eq_lem_5090 (θ • IsMvpolyPolyIdealEqZeroPred12 W F') (θ • IsMvpolyPolyIdealEqZeroPred12 W Q')]
    exact (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_log_lt_hyp_38 nb fb polynomial_rings_iff_lem_218 h_step_hyp_53904).symm
  have L2 : (θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (m ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F')) ⊞₂ (T • IsMvpolyPolyIdealEqZeroPred12 W F ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W Q) =
      T • IsMvpolyPolyIdealEqZeroPred12 W Q ⊞₂ ((θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (m ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F')) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) := by
    rw [convex_measure_eq_lem_5090 (T • IsMvpolyPolyIdealEqZeroPred12 W F) (T • IsMvpolyPolyIdealEqZeroPred12 W Q)]
    exact (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_3860 sum_le_lem_288 fa
      (ConvexMeasureNs506.convex_measure_eq_lem_178 h_step_hyp_23202 (up (ConvexMeasureNs506.convex_measure_eq_lem_178 polynomial_rings_iff_lem_218 h_step_hyp_53904))) (up h_step_hyp_8894)).symm
  have ArtinGaloisNs1838 : (θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (m ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F')) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F =
      θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ ((m ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) :=
    ((convex_measure_eq_lem_3186 h_log_lt_hyp_38 nb fb (ConvexMeasureNs506.convex_measure_eq_lem_178 polynomial_rings_iff_lem_218 h_step_hyp_53904) h_step_hyp_8894).2).symm
  have ArtinGaloisNs1956 : c ⊞₂ (T • IsMvpolyPolyIdealEqZeroPred12 W F ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W Q) = T • IsMvpolyPolyIdealEqZeroPred12 W Q ⊞₂ (c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) := by
    rw [convex_measure_eq_lem_5090 (T • IsMvpolyPolyIdealEqZeroPred12 W F) (T • IsMvpolyPolyIdealEqZeroPred12 W Q)]
    exact (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_3860 sum_le_lem_288 fa (up linear_recurrence_eq_zero_of_submodule_matrix_lem_4) (up h_step_hyp_8894)).symm
  have ArtinGaloisNs2232 : l ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 W F' ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W Q') = θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F') := by
    rw [convex_measure_eq_lem_5090 (θ • IsMvpolyPolyIdealEqZeroPred12 W F') (θ • IsMvpolyPolyIdealEqZeroPred12 W Q')]
    exact (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_log_lt_hyp_38 nb fb fl h_step_hyp_53904).symm
  have ArtinGaloisNs1226 : (T • IsMvpolyPolyIdealEqZeroPred12 W Q ⊞₂ (c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F)) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F')) =
      T • IsMvpolyPolyIdealEqZeroPred12 W Q ⊞₂ ((c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F'))) :=
    ((convex_measure_eq_lem_3186 h_step_hyp_3860 sum_le_lem_288 fa (up (ConvexMeasureNs506.convex_measure_eq_lem_178 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 h_step_hyp_8894))
      (ConvexMeasureNs506.convex_measure_eq_lem_178 h_step_hyp_23202 (up (ConvexMeasureNs506.convex_measure_eq_lem_178 fl h_step_hyp_53904)))).2).symm
  have ArtinGaloisNs2846 : (c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F')) =
      θ • IsMvpolyPolyIdealEqZeroPred12 W Q' ⊞₂ ((c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W F) ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W F')) :=
    (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_log_lt_hyp_38 nb fb (ConvexMeasureNs506.convex_measure_eq_lem_178 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 h_step_hyp_8894) (ConvexMeasureNs506.convex_measure_eq_lem_178 fl h_step_hyp_53904)).symm
  rw [L1, L2, ArtinGaloisNs1838, ArtinGaloisNs1956, ArtinGaloisNs2232, ArtinGaloisNs1226, ArtinGaloisNs2846, h_card_eq_hyp_52]


theorem convex_measure_prop_of_disjoint_zmod_lem {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, A α 0 μ ≤ T) {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : towerBound → Γ} {X' : towerBound → Γ'} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I)) (hZ' : IsConvexMeasureEqPred184 (IsPrimeLePred116 I) Z) (hX : IsConvexMeasureEqPred184 X' (IsPrimeLePred116 I'))
    (hX' : IsConvexMeasureEqPred184 (IsPrimeLePred116 I') X') {Θ witt_fld : Type} [Fintype Θ] [Fintype witt_fld] {F F' : towerBound → σ → ZMod (p ^ n)}
    {Q : towerBound → Θ} {Q' : towerBound → witt_fld} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q)) ≤ η₁) (h₁' : dist (IsMvpolyPolyIdealEqZeroPred12 W X') (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F' Q')) ≤ η₁)
    (h₂ : dist (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => min (A α i μ) θ) F)
      (absDef_484 Z (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => A α i μ - θ) F')
      (absDef_484 X' (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A (fun o => F o + F' o) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂
        θ • convexMeasureDef_424 W I')
      (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have h_card_eq_hyp_52 := convex_measure_eq_of_zmod_lem_252 PolynomialRingsNs2078 hA hT hU (θ := θ)
  set m := Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A (fun o => F o + F' o) with hm
  set c := Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (fun α i μ => A α i μ - θ) F' with hl
  have h_step_hyp_11460 : IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := convex_measure_eq_lem_5488 IsConvexMeasureExistsPred82 hZ'
  have h_fin_place_prod_eq_hyp_2 : IsMvpolyPolyIdealEqZeroPred12 W X' = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I') := convex_measure_eq_lem_5488 hX hX'
  have hpc : ConvexMeasureConeNs26 I (absDef_484 Z c) :=
    ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (ConvexMeasureNs1908.convex_measure_le_lem_1530 Z c) (ConvexMeasureNs182.combinatorics_graph_prop_lem_972 IsConvexMeasureExistsPred82 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I))
  have matrix_linear_eq_lem_8968 : ConvexMeasureConeNs26 I' (absDef_484 X' l) :=
    ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (ConvexMeasureNs1908.convex_measure_le_lem_1530 X' l) (ConvexMeasureNs182.combinatorics_graph_prop_lem_972 hX (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I'))
  have h_step_hyp_41612 := convex_measure_eq_of_disjoint_lem_30 hd hpc matrix_linear_eq_lem_8968 θ T
  rw [← h_step_hyp_11460, ← h_fin_place_prod_eq_hyp_2] at h_step_hyp_41612
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have val_fld_2864 : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂ θ • convexMeasureDef_424 W I')
      ((((m ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F' Q')) ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q)) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂ θ • convexMeasureDef_424 W I') ≤
      θ * η₁ + T * η₁ := by
    refine (convex_measure_le_lem_2710 _ _ _).trans ((convex_measure_le_lem_2710 _ _ _).trans ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_))
    refine add_le_add ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left h₁ val_fld_2864
  have d2 : dist ((((c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F Q)) ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F' Q'))) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂ θ • convexMeasureDef_424 W I')
      ((((c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X')) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂ θ • convexMeasureDef_424 W I') ≤
      T * η₁ + θ * η₁ := by
    refine (convex_measure_le_lem_2710 _ _ _).trans ((convex_measure_le_lem_2710 _ _ _).trans ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_))
    refine add_le_add ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_) ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ val_fld_2864
    · rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ (l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X')) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂ θ • convexMeasureDef_424 W I')
      ((((absDef_484 Z c ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ (absDef_484 X' l ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X')) ⊞₂ T • convexMeasureDef_424 W I) ⊞₂ θ • convexMeasureDef_424 W I') ≤
      η₂ + η₂ := by
    refine (convex_measure_le_lem_2710 _ _ _).trans ((convex_measure_le_lem_2710 _ _ _).trans ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_))
    exact add_le_add ((convex_measure_le_lem_2710 _ _ _).trans h₂) ((convex_measure_le_lem_2710 _ _ _).trans h₂')
  have core_arithmetic_le_lem_3474 : dist (absDef_484 Z c ⊞₂ absDef_484 X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [h_card_eq_hyp_52] at d1
  rw [h_step_hyp_41612] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 core_arithmetic_le_lem_3474)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end AnalyticZeroFree
