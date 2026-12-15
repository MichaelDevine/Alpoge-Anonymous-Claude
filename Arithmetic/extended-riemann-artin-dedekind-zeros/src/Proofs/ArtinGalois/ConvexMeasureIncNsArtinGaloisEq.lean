module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticNs3832
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart13
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ArtinGalois.ArtinGaloisNs1090ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs464CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs3114ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1186ArtinGalois560
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem artin_galois_eq_zero_lem_64 {u u' y : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (hk : FilteredRingGrading.WittSubspacePointsNs4 u u' y) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : AnalyticZeroFree.defect S.norm_iff_lem u y = 0 := by
  have hu0 := Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 hu
  have h_ne_zero_hyp_660 := Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  have hl := S.line x x' hx hx' h_eq_hyp_3362 (S.nu_2 y) (S.norm_iff_lem.abs_eq_zero_lem_218 y y).2.1
  have mvpoly_poly_eq_lem_1986 := (S.norm_iff_lem.convex_measure_eq_zero_lem_526 (h.W.F x) y).1
  have polynomial_rings_eq_lem_4406 := (S.norm_iff_lem.convex_measure_eq_zero_lem_526 (h.W.F x') y).1
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hu0, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy] at mvpoly_poly_eq_lem_1986
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_ne_zero_hyp_660, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy] at polynomial_rings_eq_lem_4406
  have core_arithmetic_exists_lem_758 := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 y).1 hk
  rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at core_arithmetic_exists_lem_758
  unfold AnalyticZeroFree.defect
  linarith

theorem artin_galois_prop_lem_1314 {u u' : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u') :
    FilteredRingGrading.ConvexMeasureShiftNs (S.zmodZmodDef u) (S.zmodZmodDef u') := by
  exact ArtinGaloisNs1090.artin_galois_prop_lem_1314 S hu hu' h_eq_hyp_3362

theorem artin_galois_eq_lem_10246 {u u' y : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (hk : FilteredRingGrading.WittSubspacePointsNs4 u u' y) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.zmodZmodDef u) (S.zmodZmodDef u') (S.zmodZmodDef y) ∧ tensorLiouvilleDef_126 (S.zmodZmodDef y) (S.zmodZmodDef u) = tensorLiouvilleDef_126 y u ∧
      S.zmodZmodDef (y ⊞₂ u) = S.zmodZmodDef y ⊞₂ S.zmodZmodDef u := by
  exact ArtinGaloisNs1090.artin_galois_eq_lem_10246 S hu hu' h_eq_hyp_3362 hk

theorem artin_galois_prop_lem_448 (MatrixLinearNs2220 : WittSubspaceNs122) (t : ℝ≥0) : FilteredRingGrading.ConvexMeasureShiftNs (S.zmodZmodDef (t • MatrixLinearNs2220.top h.W)) (S.zmodZmodDef (t • MatrixLinearNs2220.mvpoly_poly_eq_lem_14 h.W)) := by
  have hg : ConvexMeasureNs1526 MatrixLinearNs2220.g.1 := MatrixLinearNs2220.g.2
  have hT : Quantitative.CoreArithmeticNs3832 h (MatrixLinearNs2220.top h.W) := by
    rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := h.W)]
    have hp := convex_measure_eq_lem_3392 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 MatrixLinearNs2220.I)
    exact ⟨(ConvexMeasureNs406.F (Setoid.ker (IsPrimeLePred116 MatrixLinearNs2220.I))).move MatrixLinearNs2220.g.1, hp.move hg, (h.W.convex_measure_eq_zero_lem_816 MatrixLinearNs2220.g hp).symm⟩
  exact ArtinGaloisNs1090.artin_galois_prop_lem_1314 S (Quantitative.CoreArithmeticNs3832.smul hT t) (Quantitative.CoreArithmeticNs3832.smul (Quantitative.core_arithmetic_eq_lem_6630 MatrixLinearNs2220) t)
    ((WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := h.W) MatrixLinearNs2220).smul t)

theorem artin_galois_eq_of_disjoint_lem {κ : Type} (s : Finset κ) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (I : κ → Finset CombinatoricsGraphNs16)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (t : κ → ℝ≥0) :
    FilteredRingGrading.ConvexMeasureShiftNs (S.zmodZmodDef (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).top h.W))
      (S.zmodZmodDef (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have h_step_hyp_43114 : ∀ J : Finset CombinatoricsGraphNs16, (ConvexMeasureNs406.F (coreArithmeticDef_826 J)).CombinatoricsGraphNs34 := fun J => by
    have := convex_measure_eq_lem_3392 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)
    rwa [convex_measure_iff_lem_304] at this
  have hT : ∀ i ∈ s.toList, (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i)))).CombinatoricsGraphNs34 ∧
      (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i)))).ConvexMeasureNs1992 (I i) := fun i _ =>
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_prop_lem_1708 (t i) (h_step_hyp_43114 (I i)) (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl)
  have hN : ∀ i ∈ s.toList, (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i))).CombinatoricsGraphNs34 ∧
      (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i))).ConvexMeasureNs1992 (I i) := fun i _ =>
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_prop_lem_1708 (t i) (convex_measure_eq_lem_3806 (I i)) (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)
  have h_step_hyp_38604 := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_of_disjoint_lem_2 h.W I s.toList _ hnd hdis hT
  have convexMeasureDef_132 := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_of_disjoint_lem_2 h.W I s.toList _ hnd hdis hN
  have eT : (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).top h.W) =
      g • h.W.F (ConvexMeasureNs406.convexMeasureDef_762 (s.toList.map fun i => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i))))) := by
    unfold core_arithmetic_prop_lem_1546
    rw [show (fun i => t i • (WittSubspaceNs122.mk g (I i)).top h.W) =
        fun i => g • h.W.F (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i)))) from
        funext fun i => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_lem_48 h.W (t i) g (I i), AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_lem_2366, h_step_hyp_38604.2.2]
  have coreArithmeticDef_782 : (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W) =
      g • h.W.F (ConvexMeasureNs406.convexMeasureDef_762 (s.toList.map fun i => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i)))) := by
    unfold core_arithmetic_prop_lem_1546
    rw [show (fun i => t i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W) =
        fun i => g • h.W.F (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artinGaloisDef_560 (t i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i))) from
        funext fun i => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_lem_76 h.W (t i) g (I i), AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_lem_2366, convexMeasureDef_132.2.2]
  have hg : ConvexMeasureNs1526 g.1 := g.2
  have mvpolyPolyIdealDef_116 : Quantitative.CoreArithmeticNs3832 h (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).top h.W) := by
    rw [eT]
    exact ⟨_, h_step_hyp_38604.1.move hg, (h.W.convex_measure_eq_zero_lem_816 g h_step_hyp_38604.1).symm⟩
  have matrix_linear_eq_lem_1198 : Quantitative.CoreArithmeticNs3832 h (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W) := by
    rw [coreArithmeticDef_782]
    exact ⟨_, convexMeasureDef_132.1.move hg, (h.W.convex_measure_eq_zero_lem_816 g convexMeasureDef_132.1).symm⟩
  have hO : FilteredRingGrading.ConvexMeasureShiftNs (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).top h.W)
      (core_arithmetic_prop_lem_1546 s fun i => t i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W) := by
    rw [eT, coreArithmeticDef_782]
    unfold FilteredRingGrading.ConvexMeasureShiftNs
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_4974, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_zero_of_disjoint_lem_2 h.W I s.toList _ _ hnd hdis hT hN
      (fun i _ => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186.ArtinGaloisNs536.artin_galois_eq_zero_lem_942 h.W (t i) (I i)), ConvexMeasureNs210.convex_measure_eq_zero_lem_490]
  exact ArtinGaloisNs1090.artin_galois_prop_lem_1314 S mvpolyPolyIdealDef_116 matrix_linear_eq_lem_1198 hO

theorem artin_galois_eq_zero_lem_452 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z Z')) :
    S.CoreArithmeticNs2796 (mvpoly_poly_eq_lem_28 Z Z') = S.CoreArithmeticNs2796 Z ⊞₂ S.CoreArithmeticNs2796 Z' ∧ tensorLiouvilleDef_126 (S.CoreArithmeticNs2796 Z) (S.CoreArithmeticNs2796 Z') = 0 := by
  obtain ⟨hU, hU', hI⟩ := convex_measure_iff_lem_102.mp IsConvexMeasureExistsPred82
  have hL : Loc Z := hU.1
  have hL' : Loc Z' := hU'.1
  obtain ⟨h_step_hyp_38824, h_step_hyp_49200⟩ := convex_measure_eq_zero_lem_1022 (W := h.W) hI
  obtain ⟨u', hu', h_eq_hyp_3362, -, h_le_hyp_13218⟩ := ArtinGaloisNs464.core_arithmetic_eq_lem_19906 (h := h) IsConvexMeasureExistsPred82 1
  rw [one_smul] at h_eq_hyp_3362 h_le_hyp_13218
  have hy : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' (IsMvpolyPolyIdealEqZeroPred12 h.W Z') :=
    h_le_hyp_13218 _ (Quantitative.CoreArithmeticNs3832.coreArithmeticDef_824 (Quantitative.core_arithmetic_eq_lem_18084 hL')) (convex_measure_eq_lem_6708 hL')
  obtain ⟨-, hip, prod_prop_lem⟩ := ArtinGaloisNs1090.artin_galois_eq_lem_10246 S (Quantitative.core_arithmetic_eq_lem_18084 hL) hu' h_eq_hyp_3362 hy
  refine ⟨?_, ?_⟩
  · show S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 Z Z')) = S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z) ⊞₂ S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z')
    rw [h_step_hyp_38824, convex_measure_eq_lem_5090, prod_prop_lem, convex_measure_eq_lem_5090]
  · show tensorLiouvilleDef_126 (S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z)) (S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z')) = 0
    rw [convex_measure_eq_lem_500, hip, convex_measure_eq_lem_500, h_step_hyp_49200]

theorem artin_galois_eq_lem_7336 {Γ Δ : Type} [Fintype Γ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hZ' : IsConvexMeasureEqPred184 Z' Z) :
    tensorLiouvilleDef_126 (S.CoreArithmeticNs2796 Z) (S.CoreArithmeticNs2796 Z') = H Z' := by
  have hL : Loc Z := IsConvexMeasureExistsPred82.1
  have hL' : Loc Z' := hL.convex_measure_eq_lem_7476 hZ'
  have h_step_hyp_48842 : CoreArithmeticNs118 (fun g : Γ => (g, ())) := by
    intro q
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
    have : Nat.card {a : Γ // (a, ()) = q} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨q.1, Prod.ext rfl rfl⟩, fun x => Subtype.ext (congrArg Prod.fst x.2)⟩
    rw [this, one_mul]
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z fun _ => ()) := MatrixLinearNs1134.comp IsConvexMeasureExistsPred82 h_step_hyp_48842
  obtain ⟨u', hu', h_eq_hyp_3362, h_step_hyp_48446, -⟩ := ArtinGaloisNs464.core_arithmetic_eq_lem_19906 (h := h) hP 1
  rw [one_smul] at h_eq_hyp_3362 h_step_hyp_48446
  have hy : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' (IsMvpolyPolyIdealEqZeroPred12 h.W Z') := h_step_hyp_48446 _ ((convex_measure_eq_lem_6708 hL').mono hZ')
  obtain ⟨-, hip, -⟩ := ArtinGaloisNs1090.artin_galois_eq_lem_10246 S (Quantitative.core_arithmetic_eq_lem_18084 hL) hu' h_eq_hyp_3362 hy
  show tensorLiouvilleDef_126 (S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z)) (S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z')) = H Z'
  rw [convex_measure_eq_lem_500, hip, convex_measure_eq_lem_500, convex_measure_eq_lem_470 hL hZ']

theorem artin_galois_le_lem_406 {u u' : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (y : h.W.M.F) : tensorLiouvilleDef_126 (S.zmodZmodDef u) (S.zmodZmodDef y) ≤ -tensorLiouvilleDef_126 u' y := by
  exact ArtinGaloisNs1090.artin_galois_le_lem_406 S hu hu' h_eq_hyp_3362 y

theorem core_arithmetic_le_lem_2494 {u u' x y : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (hkx : FilteredRingGrading.WittSubspacePointsNs4 u u' x) (h_mvpoly_poly_hyp_4 : FilteredRingGrading.WittSubspacePointsNs4 u u' y) (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) :
    S.b y (S.nu_2 (x ⊞₂ u)) = S.b y (S.nu_2 x) + tensorLiouvilleDef_126 y u := by
  have hu0 := Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 hu
  have h_ne_zero_hyp_660 := Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 hu'
  have swap : ∀ {z : h.W.M.F}, FilteredRingGrading.WittSubspacePointsNs4 u u' z → FilteredRingGrading.WittSubspacePointsNs4 u' u z := fun hz a => by
    have := hz a
    unfold FilteredRingGrading.ConvexMeasureShiftNs2 at this ⊢
    linarith
  have hd : AnalyticZeroFree.defect S.norm_iff_lem u x = 0 := artin_galois_eq_zero_lem_64 S hu hu' h_eq_hyp_3362 hkx hx
  have h1 := AnalyticZeroFree.core_arithmetic_le_lem_4506 S.norm_iff_lem hy hx hu0
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h1
  have hk : FilteredRingGrading.WittSubspacePointsNs4 u u' (x ⊞₂ u) := h_eq_hyp_3362.convex_measure_eq_lem_6714 hkx h_eq_hyp_3362.convex_measure_eq_lem_3640
  have hm : (x ⊞₂ u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hu0, add_zero]
  have hd' : AnalyticZeroFree.defect S.norm_iff_lem u' (x ⊞₂ u) = 0 := artin_galois_eq_zero_lem_64 S hu' hu h_eq_hyp_3362.symm (swap hk) hm
  have h2 := AnalyticZeroFree.core_arithmetic_le_lem_4506 S.norm_iff_lem hy hm h_ne_zero_hyp_660
  rw [hd', mul_zero, Real.sqrt_zero, mul_zero, sub_zero, h_eq_hyp_3362.convex_measure_eq_lem_4070 hkx] at h2
  have h_step_hyp_9268 := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 y).1 h_mvpoly_poly_hyp_4
  linarith

theorem artin_galois_le_lem_2398 {u u' y : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (h_mvpoly_poly_hyp_4 : FilteredRingGrading.WittSubspacePointsNs4 u u' y) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (n : S.X) (hn : S.convex_measure_eq_lem_7024 n = 0) :
    S.b y n + S.b u n ≤ S.b (y ⊞₂ u) n := by
  have hu0 := Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 hu
  have hsy : ∀ r : ℝ≥0, (r • y).integrable_integral_eq_of_tendsto_lem = 0 := fun r => by rw [FilteredRingGrading.integral_le_lem_12, hy, mul_zero]
  have artin_galois_eq_lem_9628 : ∀ r : ℝ≥0, (r • u).integrable_integral_eq_of_tendsto_lem = 0 := fun r => by rw [FilteredRingGrading.integral_le_lem_12, hu0, mul_zero]
  have h_step_hyp_9268 := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 y).1 h_mvpoly_poly_hyp_4
  have h_le_hyp_5810 : ∀ r : ℝ≥0, FilteredRingGrading.WittSubspacePointsNs4 u u' (r • y) := fun r =>
    (h_eq_hyp_3362.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, ← mul_add, h_step_hyp_9268, mul_zero])
  have d1 : ∀ r : ℝ≥0, AnalyticZeroFree.defect S.norm_iff_lem u (r • y) = 0 := fun r =>
    artin_galois_eq_zero_lem_64 S hu hu' h_eq_hyp_3362 (h_le_hyp_5810 r) (hsy r)
  have deriv_sum_eq_of_mvpoly_poly_lem_92 : ∀ (a : ℝ≥0) (w z : h.W.M.F), AnalyticZeroFree.defect S.norm_iff_lem (a • w) z = a * AnalyticZeroFree.defect S.norm_iff_lem w z := by
    intro a w z
    unfold AnalyticZeroFree.defect
    have e := S.norm_iff_lem.convex_measure_eq_lem_1024 a 0 w (S.norm_iff_lem.nu_2 z)
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e
    rw [e, convex_measure_eq_lem_1146]
    ring
  have d2 : ∀ r : ℝ≥0, AnalyticZeroFree.defect S.norm_iff_lem y (r • u) = 0 := by
    intro r
    refine le_antisymm ?_ (AnalyticZeroFree.prime_le_lem_114 S.norm_iff_lem hy (artin_galois_eq_lem_9628 r))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hq : 0 < ε / (norm_integral_eq_of_measurable_lem y ^ 2 + 1) := by positivity
    set r' : ℝ≥0 := ⟨ε / (norm_integral_eq_of_measurable_lem y ^ 2 + 1), hq.le⟩ with h_step_hyp_5738
    have hr' : 0 < r' := hq
    have he : AnalyticZeroFree.defect S.norm_iff_lem (r • u) (r' • y) ≤ 0 := by rw [deriv_sum_eq_of_mvpoly_poly_lem_92, d1, mul_zero]
    have h_step_hyp_14074 := core_arithmetic_le_lem_4286 S.norm_iff_lem (artin_galois_eq_lem_9628 r) hy hr' he
    have h_eq_hyp_3454 : (r' : ℝ) = ε / (norm_integral_eq_of_measurable_lem y ^ 2 + 1) := rfl
    have hb : (r' : ℝ) * norm_integral_eq_of_measurable_lem y ^ 2 / 2 ≤ ε := by
      rw [h_eq_hyp_3454, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem y)]
    rw [zero_mul, zero_add] at h_step_hyp_14074
    linarith
  show S.norm_iff_lem.b y n + S.norm_iff_lem.b u n ≤ S.norm_iff_lem.b (y ⊞₂ u) n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD := sq_nonneg (dist n Chain2.o)
  have hq : 0 < dist n Chain2.o ^ 2 / (2 * ε) + 1 := by positivity
  set t : ℝ≥0 := ⟨dist n Chain2.o ^ 2 / (2 * ε) + 1, hq.le⟩ with h_step_hyp_45322
  have ht : 0 < t := hq
  have htv : (t : ℝ) = dist n Chain2.o ^ 2 / (2 * ε) + 1 := rfl
  have hs := sector S.norm_iff_lem hy hu0 n hn ht
  simp only [deriv_sum_eq_of_mvpoly_poly_lem_92, d1, d2, mul_zero, add_zero, zero_div, Real.sqrt_zero, sub_zero] at hs
  have hb : dist n Chain2.o ^ 2 / (2 * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity), htv]
    have : dist n Chain2.o ^ 2 / (2 * ε) * (2 * ε) = dist n Chain2.o ^ 2 := by field_simp
    nlinarith
  exact le_trans (sub_le_iff_le_add.mp hs) (add_le_add le_rfl hb)

theorem artin_galois_le_lem_1712 {u u' u'' α β β' : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u')
    (hu'' : Quantitative.CoreArithmeticNs3832 h u'') (h_step_hyp_928 : FilteredRingGrading.ConvexMeasureShiftNs u u') (h_step_hyp_60186 : FilteredRingGrading.ConvexMeasureShiftNs u u'') (hα : FilteredRingGrading.WittSubspacePointsNs4 u u' α)
    (hβ' : FilteredRingGrading.WittSubspacePointsNs4 u u' β') (hβ : FilteredRingGrading.WittSubspacePointsNs4 u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β') + norm_integral_eq_of_measurable_lem α * o := by
  exact ArtinGaloisNs3114.artin_galois_le_lem_1712 S hu hu' hu'' h_step_hyp_928 h_step_hyp_60186 hα hβ' hβ hd

theorem core_arithmetic_eq_lem_19906 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, Quantitative.CoreArithmeticNs3832 h u' ∧ FilteredRingGrading.ConvexMeasureShiftNs (t • IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' ∧
      (∀ y : h.W.M.F, ConvexMeasureConeNs2 Z y → FilteredRingGrading.WittSubspacePointsNs4 (t • IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' y) ∧
      ∀ y : h.W.M.F, ConvexMeasureConeNs14 y → ConvexMeasureConeNs2 Z' y → FilteredRingGrading.WittSubspacePointsNs4 (t • IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' y := by
  exact ArtinGaloisNs464.core_arithmetic_eq_lem_19906 IsConvexMeasureExistsPred82 t

end ArtinDedekindLSeries.ConvexMeasureIncNs
