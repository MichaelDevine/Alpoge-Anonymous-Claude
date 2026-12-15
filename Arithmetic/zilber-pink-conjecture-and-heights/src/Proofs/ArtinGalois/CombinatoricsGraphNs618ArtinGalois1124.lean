module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart28
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1226
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart39
import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs910
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1124 (w : CombinatoricsGraphNs232 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem artin_galois_prop_lem_196 (w : CombinatoricsGraphNs232 L) {Δ : Type} {Z : towerBound → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) →
      MatrixLinearNs370.ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact convex_measure_eq_zero_lem_972 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ConvexMeasureNs506.convex_measure_eq_lem_178 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

open Classical in
theorem artin_galois_prop_lem_2478 {w : CombinatoricsGraphNs232 L} {c c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA artinGaloisDef_970 : κ → ℕ} {S : κ → WittSubspaceNs8 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} {V : ∀ α, towerBound → Θ α} {Ps : Finset (CoreArithmeticNs226 L)} {s : κ → CoreArithmeticNs226 L → ℝ}
    (hyp : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) (U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps)
    (p : CoreArithmeticNs226 L) (hp : p ∈ Ps) :
    letI := U.lv.prop_fld_1292
    artinGaloisDef_1226 w J X V U.lv.MatrixLinearNs1282 s p ≤
      (w.norm_iff_lem p).b (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)
          ((w.norm_iff_lem p).nu_2 (artinGaloisDef_800 w p (fun α => U.lv.prop_fld_274 (artinGaloisDef_1122 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.prop_fld_1292
  set W₁ : towerBound → ∀ γ, convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.prop_fld_274 γ o with h_step_hyp_62484
  have h_step_hyp_18170 := (convex_measure_iff_lem_102 (E := W₁) (E' := fun o α => V α o)).mp U.lv.val_fld_5478
  obtain ⟨h_step_hyp_32666, h_le_hyp_6386, hVW⟩ := h_step_hyp_18170
  have h_poly_hyp_12 := (convex_measure_iff_lem_316 (E := U.lv.prop_fld_274)).mp h_step_hyp_32666
  have h_eq_hyp_9734 : ∀ γ, IsConvexMeasureEqPred184 (U.lv.prop_fld_274 γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : ConvexMeasureConeNs14 (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) :=
    artin_galois_prop_lem_1124 w _ fun γ _ => U.lv.Λ.coreArithmeticDef_824 γ (U.lv.prop_fld_274 γ) (h_poly_hyp_12.1 γ)
  have h_step_hyp_61160 : MatrixLinearNs370.ConvexMeasureConeNs2 W₁ (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) :=
    artin_galois_prop_lem_196 w _ fun γ _ => ConvexMeasureConeNs2.mono (U.lv.Λ.fix γ (U.lv.prop_fld_274 γ) (h_poly_hyp_12.1 γ)) (h_eq_hyp_9734 γ)
  set E : ∀ _ : κ, towerBound → PrimeZmodPrimeStruct p.1.P := fun α o => p.1.ι (w.artinGaloisDef_1058 1 (X α) o) with h_step_hyp_46612
  have hE : ∀ α, IsConvexMeasureEqPred184 (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [h_step_hyp_62484, U.lv.prop_fld_1042] at h1
    simp only [h_step_hyp_46612, CombinatoricsGraphNs232.artinGaloisDef_1058, h1]
  have h_step_hyp_5732 := ((convex_measure_iff_lem_316 (E := fun α o => (X α o, V α o))).mp hyp.deriv_norm_eventually_lem).2
  have h_lt_hyp_2190 : CombinatoricsGraphNs454 E := core_arithmetic_eq_lem_23552 h_step_hyp_5732 (fun α convexMeasureDef_152 => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) convexMeasureDef_152.1))
  have key := w.artin_galois_eq_lem_8498 p h_step_hyp_32666.1 h_le_hyp_6386 hVW.symm hΛ h_step_hyp_61160 hE h_lt_hyp_2190 (fun α => (s α p).toNNReal)
  have h_step_hyp_16344 : artinGaloisDef_800 w p (fun α => U.lv.prop_fld_274 (artinGaloisDef_1122 ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      AnalyticZeroFree.coreArithmeticDef_1216 w.W E (fun α => (s α p).toNNReal) := by
    have IsConvexMeasureExistsPred82 : (fun α o => p.1.ι (w.artinGaloisDef_1058 1 (U.lv.prop_fld_274 (artinGaloisDef_1122 (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : towerBound → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.artinGaloisDef_1058 1 Y o)) (U.lv.prop_fld_1042 α)
    unfold artinGaloisDef_800
    exact congrArg (fun Z => AnalyticZeroFree.coreArithmeticDef_1216 w.W Z (fun α => (s α p).toNNReal)) IsConvexMeasureExistsPred82
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [h_step_hyp_16344, ← hsum]
  unfold artinGaloisDef_1226
  rw [← U.lv.witt_eq_of_prime_lem_20]
  exact key

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs910
