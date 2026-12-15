module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1226
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois854
public import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs610
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree

theorem artin_galois_eq_zero_lem_542 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, towerBound → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (coreArithmeticDef_1216 W Z t).integrable_integral_eq_of_tendsto_lem = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.integrable_integral_eq_of_tendsto_lem = 0) → (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold coreArithmeticDef_1216 core_arithmetic_prop_lem_1546
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [FilteredRingGrading.integral_le_lem_12, AnalyticZeroFree.combinatorics_graph_eq_zero_lem_344 W (hL j), mul_zero]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs610

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_le_lem_1910 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hX : MatrixLinearNs1134 fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (val_fld_2002 : ℝ≥0)
    (hst : s = val_fld_2002 • t) :
    (w.norm_iff_lem p).b y ((w.norm_iff_lem p).nu_2 (artinGaloisDef_800 w p X s)) ≤
      val_fld_2002 * tensorLiouvilleDef_126 (w.primeDef_126 p y) (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (X α)) t) + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have hU := convex_measure_iff_lem_316.mp hX
  have hL : ∀ α, Loc (artinGaloisDef_854 p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)
  have hC : CombinatoricsGraphNs454 fun α => artinGaloisDef_854 p (X α) := core_arithmetic_eq_lem_23552 hU.2 fun _ x => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)
  have hs : artinGaloisDef_800 w p X s = val_fld_2002 • artinGaloisDef_800 w p X t := by
    rw [hst]
    exact convex_measure_eq_lem_4372 w.W val_fld_2002 t
  have h_step_hyp_26672 : w.primeDef_126 p (artinGaloisDef_800 w p X t) = coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (X α)) t :=
    artin_galois_eq_lem_2588 w p hC hL t
  have hm : (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (X α)) t).integrable_integral_eq_of_tendsto_lem = 0 :=
    ArtinGaloisNs610.artin_galois_eq_zero_lem_542 _ hL t
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 ((w.A.res p.1.P).M.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (AnalyticZeroFree.Field.TensorLiouvilleNs6.core_arithmetic_le_lem_2422 (w.res p) y (artinGaloisDef_800 w p X t) val_fld_2002).trans (le_of_eq ?_)
  change val_fld_2002 * tensorLiouvilleDef_126 (w.primeDef_126 p y).matrix_linear_eq_lem_3254 (w.primeDef_126 p (artinGaloisDef_800 w p X t)).matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 = _
  rw [h_step_hyp_26672, FilteredRingGrading.convex_measure_eq_lem_3122 h_sum_hyp_258, hm, mul_zero, sub_zero]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
