module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L)

namespace ArtinGaloisNs536

def artinGaloisDef_560 (ξ : ℝ≥0) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 CombinatoricsGraphNs16 := if ξ = 0 then ConvexMeasureNs406.mvpoly_poly_eq_lem_20 else x.tensorLiouvilleDef_6 (ξ : ℝ)

variable {K : Type} [Field K] (M : ConvexMeasureNs210 K)

theorem artin_galois_eq_lem_3084 (ξ : ℝ≥0) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) : M.F (artinGaloisDef_560 ξ x) = ξ • M.F x := by
  unfold artinGaloisDef_560
  split_ifs with hξ
  · subst hξ
    rw [M.integral_ne_zero_lem_4, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
  · exact M.scale ξ x hξ hx

theorem artin_galois_prop_lem_1708 (ξ : ℝ≥0) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} {J : Finset CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (matrix_eq_zero_lem_168 : x.ConvexMeasureNs1992 J) :
    (artinGaloisDef_560 ξ x).CombinatoricsGraphNs34 ∧ (artinGaloisDef_560 ξ x).ConvexMeasureNs1992 J := by
  unfold artinGaloisDef_560
  split_ifs with hξ
  · exact ⟨convex_measure_eq_lem_7592.zero, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩
  · have h0 : (0 : ℝ) < (ξ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hξ)
    exact ⟨convex_measure_eq_lem_7592.scale hx h0, matrix_eq_zero_lem_168.tensorLiouvilleDef_6 h0⟩

theorem artin_galois_eq_lem_2366 {ι : Type} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (l : List ι) (v : ι → M.M.F) :
    (l.map fun i => g • v i).foldr (· ⊞₂ ·) 0 = g • (l.map v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.foldr_nil, ConvexMeasureNs210.convex_measure_eq_lem_14, M.convex_measure_eq_zero_lem_490]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
    rw [M.convex_measure_eq_lem_4974]

theorem artin_galois_eq_of_disjoint_lem_2 {ι : Type} [DecidableEq ι] (I : ι → Finset CombinatoricsGraphNs16) (l : List ι) (x : ι → ConvexMeasureNs406 CombinatoricsGraphNs16) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).CombinatoricsGraphNs34 ∧ (x i).ConvexMeasureNs1992 (I i)) :
    (ConvexMeasureNs406.convexMeasureDef_762 (l.map x)).CombinatoricsGraphNs34 ∧ (ConvexMeasureNs406.convexMeasureDef_762 (l.map x)).ConvexMeasureNs1992 (l.toFinset.biUnion I) ∧
      (l.map fun i => M.F (x i)).foldr (· ⊞₂ ·) 0 = M.F (ConvexMeasureNs406.convexMeasureDef_762 (l.map x)) := by
  induction l with
  | nil => exact ⟨convex_measure_eq_lem_7592.zero, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, M.integral_ne_zero_lem_4.symm⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
      (fun i hi => hx i (List.mem_cons_of_mem a hi))
    have hxa := hx a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hnd.1 (he ▸ hj'))
    have e : ConvexMeasureNs406.convexMeasureDef_762 ((a :: l).map x) = (x a).add (ConvexMeasureNs406.convexMeasureDef_762 (l.map x)) := rfl
    rw [e, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨convex_measure_eq_lem_7592.add hxa.1 ih'.1 hxa.2 ih'.2.1 hd, hxa.2.add ih'.2.1 hd, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [ih'.2.2, M.add _ _ _ _ hxa.2 ih'.2.1 hd]

theorem artin_galois_eq_zero_of_disjoint_lem_2 {ι : Type} [DecidableEq ι] (I : ι → Finset CombinatoricsGraphNs16) (l : List ι) (x y : ι → ConvexMeasureNs406 CombinatoricsGraphNs16) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).CombinatoricsGraphNs34 ∧ (x i).ConvexMeasureNs1992 (I i))
    (hy : ∀ i ∈ l, (y i).CombinatoricsGraphNs34 ∧ (y i).ConvexMeasureNs1992 (I i)) (hxy : ∀ i ∈ l, M.F (x i) ⊞₂ M.F (y i) = 0) :
    M.F (ConvexMeasureNs406.convexMeasureDef_762 (l.map x)) ⊞₂ M.F (ConvexMeasureNs406.convexMeasureDef_762 (l.map y)) = 0 := by
  induction l with
  | nil => rw [show ConvexMeasureNs406.convexMeasureDef_762 (([] : List ι).map x) = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 from rfl,
      show ConvexMeasureNs406.convexMeasureDef_762 (([] : List ι).map y) = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 from rfl, M.integral_ne_zero_lem_4, convex_measure_eq_lem_2852]
  | cons a l ih =>
    have h_step_hyp_410 := List.nodup_cons.mp hnd
    have h_disjoint_ne_hyp_2 : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j) :=
      fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij
    have hx' : ∀ i ∈ l, (x i).CombinatoricsGraphNs34 ∧ (x i).ConvexMeasureNs1992 (I i) := fun i hi => hx i (List.mem_cons_of_mem a hi)
    have hy' : ∀ i ∈ l, (y i).CombinatoricsGraphNs34 ∧ (y i).ConvexMeasureNs1992 (I i) := fun i hi => hy i (List.mem_cons_of_mem a hi)
    have ih' := ih h_step_hyp_410.2 h_disjoint_ne_hyp_2 hx' hy' (fun i hi => hxy i (List.mem_cons_of_mem a hi))
    have matrixLinearDef_1608 := artin_galois_eq_of_disjoint_lem_2 M I l x h_step_hyp_410.2 h_disjoint_ne_hyp_2 hx'
    have IsMatrixSumEqPred2 := artin_galois_eq_of_disjoint_lem_2 M I l y h_step_hyp_410.2 h_disjoint_ne_hyp_2 hy'
    have hxa := hx a List.mem_cons_self
    have hya := hy a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => h_step_hyp_410.1 (he ▸ hj'))
    rw [show ConvexMeasureNs406.convexMeasureDef_762 ((a :: l).map x) = (x a).add (ConvexMeasureNs406.convexMeasureDef_762 (l.map x)) from rfl,
      show ConvexMeasureNs406.convexMeasureDef_762 ((a :: l).map y) = (y a).add (ConvexMeasureNs406.convexMeasureDef_762 (l.map y)) from rfl,
      M.add _ _ _ _ hxa.2 matrixLinearDef_1608.2.1 hd, M.add _ _ _ _ hya.2 IsMatrixSumEqPred2.2.1 hd, convex_measure_eq_lem_5090 (M.F (x a)), convex_measure_eq_lem_5090 (M.F (y a))]
    have p1 : CoreArithmeticNs3666.ConvexMeasureNs1122 (M.F (x a)) (M.F (y a)) (M.F (ConvexMeasureNs406.convexMeasureDef_762 (l.map x))) := by
      unfold CoreArithmeticNs3666.ConvexMeasureNs1122
      rw [M.convex_measure_eq_zero_of_disjoint_lem_6 matrixLinearDef_1608.2.1 hxa.2 hd.symm, M.convex_measure_eq_zero_of_disjoint_lem_6 matrixLinearDef_1608.2.1 hya.2 hd.symm, add_zero]
    have p2 : CoreArithmeticNs3666.ConvexMeasureNs1122 (M.F (x a)) (M.F (y a)) (M.F (ConvexMeasureNs406.convexMeasureDef_762 (l.map y))) := by
      unfold CoreArithmeticNs3666.ConvexMeasureNs1122
      rw [M.convex_measure_eq_zero_of_disjoint_lem_6 IsMatrixSumEqPred2.2.1 hxa.2 hd.symm, M.convex_measure_eq_zero_of_disjoint_lem_6 IsMatrixSumEqPred2.2.1 hya.2 hd.symm, add_zero]
    exact (convex_measure_eq_zero_lem_826 (hxy a List.mem_cons_self) ih' p1 p2).1

theorem artin_galois_eq_lem_48 (c : ℝ≥0) (g : convexMeasureDef_312) (J : Finset CombinatoricsGraphNs16) :
    c • (WittSubspaceNs122.mk g J).top M = g • M.F (artinGaloisDef_560 c (ConvexMeasureNs406.F (coreArithmeticDef_826 J))) := by
  have hp : (ConvexMeasureNs406.F (coreArithmeticDef_826 J)).CombinatoricsGraphNs34 := by
    have := convex_measure_eq_lem_3392 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)
    rwa [convex_measure_iff_lem_304] at this
  rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem, artin_galois_eq_lem_3084 M c hp]
  show c • (g • M.F (ConvexMeasureNs406.F (Setoid.ker (IsPrimeLePred116 J)))) = _
  rw [convex_measure_iff_lem_304]
  exact (convex_measure_eq_lem_360 M g c _).symm

theorem artin_galois_eq_lem_76 (c : ℝ≥0) (g : convexMeasureDef_312) (J : Finset CombinatoricsGraphNs16) :
    c • (WittSubspaceNs122.mk g J).mvpoly_poly_eq_lem_14 M = g • M.F (artinGaloisDef_560 c (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ J)) := by
  rw [artin_galois_eq_lem_3084 M c (convex_measure_eq_lem_3806 J)]
  exact (convex_measure_eq_lem_360 M g c _).symm

theorem artin_galois_eq_zero_lem_942 (c : ℝ≥0) (J : Finset CombinatoricsGraphNs16) :
    M.F (artinGaloisDef_560 c (ConvexMeasureNs406.F (coreArithmeticDef_826 J))) ⊞₂ M.F (artinGaloisDef_560 c (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ J)) = 0 := by
  rw [artin_galois_eq_lem_3084 M c (convex_measure_eq_lem_3392 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J) |> fun h => by rwa [convex_measure_iff_lem_304] at h), artin_galois_eq_lem_3084 M c (convex_measure_eq_lem_3806 J)]
  exact FilteredRingGrading.ConvexMeasureShiftNs.smul (M.convex_measure_eq_lem_4324 J) c

end ArtinGaloisNs536

theorem artin_galois_eq_of_disjoint_lem {ι : Type} (s : Finset ι) (g : convexMeasureDef_312) (I : ι → Finset CombinatoricsGraphNs16)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    FilteredRingGrading.ConvexMeasureShiftNs (h.primeDef_126 p (core_arithmetic_prop_lem_1546 s fun i => c i • (WittSubspaceNs122.mk g (I i)).top h.W))
      (h.primeDef_126 p (core_arithmetic_prop_lem_1546 s fun i => c i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have h_step_hyp_43114 : ∀ J : Finset CombinatoricsGraphNs16, (ConvexMeasureNs406.F (coreArithmeticDef_826 J)).CombinatoricsGraphNs34 := fun J => by
    have := convex_measure_eq_lem_3392 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)
    rwa [convex_measure_iff_lem_304] at this
  have hT : ∀ i ∈ s.toList, (ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i)))).CombinatoricsGraphNs34 ∧
      (ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i)))).ConvexMeasureNs1992 (I i) := fun i _ =>
    ArtinGaloisNs536.artin_galois_prop_lem_1708 (c i) (h_step_hyp_43114 (I i)) (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl)
  have hN : ∀ i ∈ s.toList, (ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i))).CombinatoricsGraphNs34 ∧
      (ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i))).ConvexMeasureNs1992 (I i) := fun i _ =>
    ArtinGaloisNs536.artin_galois_prop_lem_1708 (c i) (convex_measure_eq_lem_3806 (I i)) (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)
  have h_step_hyp_38604 := ArtinGaloisNs536.artin_galois_eq_of_disjoint_lem_2 h.W I s.toList _ hnd hdis hT
  have convexMeasureDef_132 := ArtinGaloisNs536.artin_galois_eq_of_disjoint_lem_2 h.W I s.toList _ hnd hdis hN
  have eT : (core_arithmetic_prop_lem_1546 s fun i => c i • (WittSubspaceNs122.mk g (I i)).top h.W) =
      g • h.W.F (ConvexMeasureNs406.convexMeasureDef_762 (s.toList.map fun i => ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i))))) := by
    unfold core_arithmetic_prop_lem_1546
    rw [show (fun i => c i • (WittSubspaceNs122.mk g (I i)).top h.W) =
        fun i => g • h.W.F (ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.F (coreArithmeticDef_826 (I i)))) from
        funext fun i => ArtinGaloisNs536.artin_galois_eq_lem_48 h.W (c i) g (I i), ArtinGaloisNs536.artin_galois_eq_lem_2366, h_step_hyp_38604.2.2]
  have coreArithmeticDef_782 : (core_arithmetic_prop_lem_1546 s fun i => c i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W) =
      g • h.W.F (ConvexMeasureNs406.convexMeasureDef_762 (s.toList.map fun i => ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i)))) := by
    unfold core_arithmetic_prop_lem_1546
    rw [show (fun i => c i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W) =
        fun i => g • h.W.F (ArtinGaloisNs536.artinGaloisDef_560 (c i) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I i))) from
        funext fun i => ArtinGaloisNs536.artin_galois_eq_lem_76 h.W (c i) g (I i), ArtinGaloisNs536.artin_galois_eq_lem_2366, convexMeasureDef_132.2.2]
  rw [eT, coreArithmeticDef_782]
  unfold FilteredRingGrading.ConvexMeasureShiftNs
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]
  rw [h.convex_measure_eq_lem_7158 p, h.convex_measure_eq_lem_7158 p, h.witt_subspace_eq_of_prime_lem_82 p _ h_step_hyp_38604.1, h.witt_subspace_eq_of_prime_lem_82 p _ convexMeasureDef_132.1, ← ConvexMeasureNs210.convex_measure_eq_lem_4974,
    ArtinGaloisNs536.artin_galois_eq_zero_of_disjoint_lem_2 (h.A.res p.1.P) I s.toList _ _ hnd hdis hT hN
      (fun i _ => ArtinGaloisNs536.artin_galois_eq_zero_lem_942 (h.A.res p.1.P) (c i) (I i)), ConvexMeasureNs210.convex_measure_eq_zero_lem_490]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186
