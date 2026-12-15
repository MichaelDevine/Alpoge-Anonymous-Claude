module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1672

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
  (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

theorem artin_galois_eq_lem_916 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) : Loc fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o) := h.1

theorem artin_galois_eq_lem_2462 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) : Loc fun o => fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o :=
  (R.artin_galois_eq_lem_916 h).comp fun v k => coreArithmeticDef_818 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (v.1 k) (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (v.2 (R.absDef_362 k)))

theorem artin_galois_eq_lem_1350 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) :
    Loc fun o => ((fun b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)), fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o) :=
  (R.artin_galois_eq_lem_916 h).comp fun v => ((fun b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (v.2 b))),
    fun k => coreArithmeticDef_818 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (v.1 k) (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (v.2 (R.absDef_362 k))))

theorem artin_galois_eq_zero_lem_850 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) : (R.CoreArithmeticNs1604 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 :=
  ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (convex_measure_eq_lem_3042 (R.artin_galois_eq_lem_2462 h))

theorem artin_galois_eq_zero_lem_730 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) : (R.MatrixLinearNs1124 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 :=
  ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (convex_measure_eq_lem_3042 (R.artin_galois_eq_lem_1350 h))

end ArtinDedekindLSeries.ArtinGaloisNs1672

namespace ArtinDedekindLSeries.ArtinGaloisNs1672

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
  (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

theorem artin_galois_prop_lem_456 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {ι : Type} (s : Finset ι) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, ConvexMeasureConeNs14 (y i)) : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s y) := by
  show ConvexMeasureConeNs14 ((s.toList.map y).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, ConvexMeasureConeNs14 (y i)) → ConvexMeasureConeNs14 ((l.map y).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := w.artin_galois_eq_lem_1964
      exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.convex_measure_prop_lem_88 w.toConvexMeasureReductionNs.toExt).2.1 _ _ (hl i List.mem_cons_self)
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem artin_galois_prop_lem_736 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    [NeZero ArtinGaloisNs846.q] (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) (k : R.ArtinGaloisNs1844) : MatrixLinearNs1134 (X k) := by
  have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o k => X k o) (fun o b => artinGaloisDef_1172 b o)) := h
  exact (convex_measure_iff_lem_316.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h1)).1 k

theorem artin_galois_eq_zero_lem_128 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) (hT : ∀ k, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)))
    (hA : ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q) : (R.IsZmodZmodExistsPred8 X).integrable_integral_eq_of_tendsto_lem = 0 := by
  have := ArtinGaloisNs846.val_fld_724
  apply ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem
  exact artin_galois_prop_lem_456 ArtinGaloisNs846.w _ _ fun k _ => R.ℛ.coreArithmeticDef_824 (X k) (hT k) hA (R.artin_galois_prop_lem_736 h k)

end ArtinDedekindLSeries.ArtinGaloisNs1672

namespace ArtinDedekindLSeries.ArtinGaloisNs1672

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
  (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

theorem artin_galois_prop_lem_604 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    [NeZero ArtinGaloisNs846.q] (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) (b : Fin ArtinGaloisNs846.I) : MatrixLinearNs1134 (artinGaloisDef_1172 b) := by
  have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o k => X k o) (fun o b => artinGaloisDef_1172 b o)) := h
  exact (convex_measure_iff_lem_316.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h1)).1 b

theorem artin_galois_eq_zero_lem_706 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) (h1 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106) (h2 : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ R.sc'.n) (hA : ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 R.q')
    (p : R.supp) (v : Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L)
    (core_arithmetic_eq_lem_15176 : ∀ b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v b)) : (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 := by
  have := ArtinGaloisNs846.val_fld_724
  apply ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem
  refine (Ext.convex_measure_prop_lem_88 ArtinGaloisNs846.w.toConvexMeasureReductionNs.toExt).2.1 _ _ ?_ ((convex_measure_eq_lem_3042 (R.artin_galois_eq_lem_2462 h)).smul _)
  refine artin_galois_prop_lem_456 ArtinGaloisNs846.w _ _ fun b _ => ?_
  have hT : ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v b)) :=
    ⟨h1, h2, (R.L' p).g, (R.L' p).exp_eventually_lem_18, (R.L' p).prop_fld_2382, (core_arithmetic_eq_lem_15176 b).2.2.2.1⟩
  exact (R.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) hT hA (R.artin_galois_prop_lem_604 h b)).smul _

end ArtinDedekindLSeries.ArtinGaloisNs1672
