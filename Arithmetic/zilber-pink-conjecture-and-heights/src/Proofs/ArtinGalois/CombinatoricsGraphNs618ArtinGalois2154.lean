module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1226
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart39
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2154 (w : CombinatoricsGraphNs232 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, ConvexMeasureConeNs14 (u i)) : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, ConvexMeasureConeNs14 (u i)) → ConvexMeasureConeNs14 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.artin_galois_eq_lem_1964
      exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.convex_measure_prop_lem_88 w.toConvexMeasureReductionNs.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem artin_galois_prop_lem_1974 (w : CombinatoricsGraphNs232 L) {Δ : Type} {Z : towerBound → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  intro g hg
  rw [abs_eq_lem_178]
  unfold core_arithmetic_prop_lem_1546
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_lem_1444 {c c₂ cF : ℕ} (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ)
    (hC : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) (U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps) (p : CoreArithmeticNs226 L) :
    letI := U.lv.prop_fld_1292
    artinGaloisDef_1226 w J X V U.lv.MatrixLinearNs1282 s p ≤
      (w.norm_iff_lem p).b (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ((w.norm_iff_lem p).nu_2 (artinGaloisDef_800 w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.prop_fld_1292
  have hu := convex_measure_iff_lem_102.mp U.lv.val_fld_5478
  have hW := convex_measure_iff_lem_316.mp hu.1
  have h_eq_hyp_9734 : ∀ γ, IsConvexMeasureEqPred184 (U.lv.prop_fld_274 γ) (fun o γ' => U.lv.prop_fld_274 γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : ConvexMeasureConeNs14 (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) :=
    ArtinGaloisNs816.artin_galois_prop_lem_2154 w _ fun γ _ => U.lv.Λ.coreArithmeticDef_824 γ _ (hW.1 γ)
  have h_step_hyp_61160 : MatrixLinearNs370.ConvexMeasureConeNs2 (fun o γ' => U.lv.prop_fld_274 γ' o) (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) :=
    ArtinGaloisNs816.artin_galois_prop_lem_1974 w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (h_eq_hyp_9734 γ)
  have hE : ∀ α, IsConvexMeasureEqPred184 (fun o => p.1.ι (w.artinGaloisDef_1058 1 (X α) o)) (fun o γ' => U.lv.prop_fld_274 γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.prop_fld_274 (Sum.inl α) o = U.lv.prop_fld_274 (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.prop_fld_1042] at h2
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h1]
  have h_lt_hyp_2190 : CombinatoricsGraphNs454 (fun α o => p.1.ι (w.artinGaloisDef_1058 1 (X α) o)) := by
    refine AnalyticZeroFree.CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 (convex_measure_iff_lem_316.mp hC.deriv_norm_eventually_lem).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h1]
  have key := CombinatoricsGraphNs232.artin_galois_eq_lem_8498 w p hu.1.1 hu.2.1 hu.2.2.symm hΛ h_step_hyp_61160 hE h_lt_hyp_2190 (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold artinGaloisDef_1226 artinGaloisDef_800
  rw [← U.lv.witt_eq_of_prime_lem_20]
  exact key

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
