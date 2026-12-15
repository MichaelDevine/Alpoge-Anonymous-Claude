module

public import Proofs.ConvexMeasure.ConePrimeZmodLt
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLePart2
import Proofs.CoreArithmetic.IsSaturatedCoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.CoreArithmetic.CoreArithmeticNs74CoreArithmetic2112Part2
import Proofs.CoreArithmetic.CoreArithmeticNs74LimitsCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1348MatrixLinearEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_zmod_lem_80 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α))
    (hb : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (b α)) (hab : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α i μ ≤ b α i μ)
    {h : (towerBound → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ e : ℝ} (hδ : 0 ≤ δ)
    (h_step_hyp_32836 : IsConvexMeasureLePred118 δ h (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b))
    (he : ∀ E : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 E →
      tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a E) - tensorLiouvilleDef_126 (h E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a E) ≤ e) :
    IsConvexMeasureLePred118 (√(2 * e + 4 * δ * √(∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a α) (a α)))) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a) h := by
  classical
  set P := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a
  set M := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b
  set N := √(∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a α) (a α)) with h_step_hyp_57466
  have IsPrimeCardLePred : ConvexMeasureStruct116 P := AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha
  have zmod_le_lem_104 : ConvexMeasureStruct116 M := AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S hb
  have h_eq_hyp_7050 : Le P P := AnalyticZeroFree.Cone.core_arithmetic_le_lem_760 S ha ha fun _ _ _ _ => le_rfl
  have h_eq_hyp_5400 : Le P M := AnalyticZeroFree.Cone.core_arithmetic_le_lem_760 S ha hb hab
  have val_fld_4070 : 0 ≤ N := Real.sqrt_nonneg _
  have mvpoly_poly_sum_eq_lem_8 : ∀ F : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 F → norm_integral_eq_of_measurable_lem (P F) = N := by
    intro F hF
    have h2 : norm_integral_eq_of_measurable_lem (P F) ^ 2 = ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a α) (a α) := by
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]; exact AnalyticZeroFree.Cone.sum_eq_lem_664 S ha ha hF
    rw [h_step_hyp_57466, ← h2, Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)]
  have hba : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n ((b + a) α) := fun α => by
    obtain ⟨m1, ⟨WittSubspaceNs1172, h1⟩, d1, matrix_linear_mem_lem_1776⟩ := hb α
    obtain ⟨log_sum_prod_exists_lem, ⟨SchemesCurvesNs650, h2⟩, d2, matrix_linear_ne_zero_lem_38⟩ := ha α
    refine ⟨fun m => (m1 m).add (log_sum_prod_exists_lem m), ⟨WittSubspaceNs1172 + SchemesCurvesNs650, fun m μ => add_le_add (h1 m μ) (h2 m μ)⟩,
      fun m μ => add_le_add (d1 m μ) (d2 m μ), fun m hm => ?_⟩
    simp only [Pi.add_apply, matrix_linear_mem_lem_1776 m hm, matrix_linear_ne_zero_lem_38 m hm, add_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α 0 μ ≤ K := by
    choose c hc using fun α => (ha α).2.1
    exact ⟨∑ α, c α, fun α μ _ =>
      (hc α 0 μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  have h_step_hyp_56518 : Le P fun F => K • IsMvpolyPolyIdealEqZeroPred12 W F := AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S ha hK
  have h_step_hyp_52440 : ConvexMeasureStruct116 fun F : towerBound → σ → ZMod (p ^ n) => K • IsMvpolyPolyIdealEqZeroPred12 W F := PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 K
  have h_step_hyp_60748 : ∀ {Γ₁ : Type} (Z : towerBound → Γ₁), MatrixLinearNs370.ConvexMeasureConeNs2 Z (0 : W.M.F) := by
    intro Γ₁ Z g _
    calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
      _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
      _ = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
  have h_step_hyp_56474 : MatrixLinearNs370.ConvexMeasureConeNs14 (0 : W.M.F) := by
    intro q _
    exact (CoreArithmeticNs3666.convex_measure_eq_zero_lem_578 q).le
  have polynomial_rings_eq_lem_4466 : ∀ {Γ₁ Γ₂ : Type} (X : towerBound → Γ₁) (f : Γ₁ → Γ₂), IsConvexMeasureEqPred184 (fun ω => f (X ω)) X := by
    intro Γ₁ Γ₂ X f ω ω' hω
    exact congrArg f hω
  have polynomial_rings_eq_lem_3886 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : towerBound → Γ₁} {Z' : towerBound → Γ₂}, Indep Z Z' →
      ∀ {x x' y : W.M.F}, MatrixLinearNs370.ConvexMeasureConeNs14 x → MatrixLinearNs370.ConvexMeasureConeNs14 x' → MatrixLinearNs370.ConvexMeasureConeNs14 (x ⊞₂ x') →
      MatrixLinearNs370.ConvexMeasureConeNs2 Z x → MatrixLinearNs370.ConvexMeasureConeNs2 Z x' → MatrixLinearNs370.ConvexMeasureConeNs2 Z' y → (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x x' y hx hx' hxx fx fx' polynomial_rings_eq_lem_7266
    have := (convex_measure_eq_lem_7626 hi hx hx' hxx fx fx' polynomial_rings_eq_lem_7266 (h_step_hyp_60748 Z')).2.2
    simpa only [CoreArithmeticNs3666.convex_measure_eq_lem_2852] using this
  have h_step_hyp_12080 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : towerBound → Γ₁} {Z' : towerBound → Γ₂}, Indep Z Z' →
      ∀ {x y y' : W.M.F}, MatrixLinearNs370.ConvexMeasureConeNs14 x → MatrixLinearNs370.ConvexMeasureConeNs2 Z x → MatrixLinearNs370.ConvexMeasureConeNs2 Z' y →
      MatrixLinearNs370.ConvexMeasureConeNs2 Z' y' → (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x y y' hx fx polynomial_rings_eq_lem_7266 h_eq_hyp_1952
    have hx0 : MatrixLinearNs370.ConvexMeasureConeNs14 (x ⊞₂ 0) := by rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852 x]
    have := (convex_measure_eq_lem_7626 hi hx h_step_hyp_56474 hx0 fx (h_step_hyp_60748 Z) polynomial_rings_eq_lem_7266 h_eq_hyp_1952).2.2
    simpa only [CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438] using this
  rw [convex_measure_iff_lem_148]
  intro T hT
  obtain ⟨G, hG, h_step_hyp_14776⟩ := sum_eq_zero_of_submodule_card_lem ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) hT.1
  have MatrixLinearNs1676 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 G T) := convex_measure_iff_lem_102.mpr ⟨hG, hT, h_step_hyp_14776⟩
  have mk : ∀ {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
      (f : ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) × (σ → ZMod (p ^ n)) → Δ),
      (∀ x y, f (x + y) = f x + f y) → Function.Surjective f → MatrixLinearNs1134 fun ω => f (G ω, T ω) :=
    fun f hf hs => PlacedTensorLiouville.Heights.CoreArithmeticNs1348.core_arithmetic_eq_of_surj_lem_8 MatrixLinearNs1676 f hf hs
  set B : towerBound → σ → ZMod (p ^ n) := fun ω => (G ω).1
  set R : towerBound → σ → ZMod (p ^ n) := fun ω => (G ω).2
  set B₀ : towerBound → σ → ZMod (p ^ n) := fun ω => B ω - R ω
  set T₀ : towerBound → σ → ZMod (p ^ n) := fun ω => R ω + T ω
  set B' : towerBound → σ → ZMod (p ^ n) := fun ω => B ω + T ω
  have h_step_hyp_60724 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B T) := mk (fun q => (q.1.1, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have h_step_hyp_43248 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T R) := mk (fun q => (q.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.2), y.1), by ext <;> simp⟩
  have h_step_hyp_44636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 R T) := mk (fun q => (q.1.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1), y.2), by ext <;> simp⟩
  have h_step_hyp_3938 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T₀ T) := mk (fun q => (q.1.2 + q.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1 - y.2), y.2), by ext <;> simp⟩
  have h_step_hyp_10596 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ R) := mk (fun q => (q.1.1 - q.1.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1 + y.2, y.2), 0), by ext <;> simp⟩
  have h_step_hyp_51374 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ T₀) := mk (fun q => (q.1.1 - q.1.2, q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have h_step_hyp_46454 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 R (mvpoly_poly_eq_lem_28 B₀ T₀)) := mk (fun q => (q.1.2, (q.1.1 - q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1 + y.1, y.1), y.2.2 - y.1), by ext <;> simp⟩
  have h_step_hyp_31660 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B₀ R) T₀) := mk (fun q => ((q.1.1 - q.1.2, q.1.2), q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1 + y.1.2, y.1.2), y.2 - y.1.2), by ext <;> simp⟩
  have h_step_hyp_37190 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B (mvpoly_poly_eq_lem_28 R T₀)) := mk (fun q => (q.1.1, (q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2 - y.2.1), by ext <;> simp⟩
  have h_step_hyp_28910 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B (mvpoly_poly_eq_lem_28 R T)) := mk (fun q => (q.1.1, (q.1.2, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2), by ext <;> simp⟩
  have h_step_hyp_13882 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 T R) B') := mk (fun q => ((q.2, q.1.2), q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1.1, y.1.2), y.1.1), by ext <;> simp⟩
  have h_step_hyp_58636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T B') := mk (fun q => (q.2, q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1, 0), y.1), by ext <;> simp⟩
  have h_step_hyp_55696 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 R (mvpoly_poly_eq_lem_28 B T)) := mk (fun q => (q.1.2, (q.1.1, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1, y.1), y.2.2), by ext <;> simp⟩
  have h_step_hyp_35604 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B T) R) := mk (fun q => ((q.1.1, q.2), q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1, y.2), y.1.2), by ext <;> simp⟩
  have h_step_hyp_59216 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B R) T) := MatrixLinearNs1676
  have hB : MatrixLinearNs1134 B := (convex_measure_iff_lem_102.mp h_step_hyp_60724).1
  have h_step_hyp_38844 : Indep B T := (convex_measure_iff_lem_102.mp h_step_hyp_60724).2.2
  have hR : MatrixLinearNs1134 R := (convex_measure_iff_lem_102.mp h_step_hyp_44636).1
  have h_step_hyp_58094 : Indep R T := (convex_measure_iff_lem_102.mp h_step_hyp_44636).2.2
  have hB₀ : MatrixLinearNs1134 B₀ := (convex_measure_iff_lem_102.mp h_step_hyp_10596).1
  have hT₀ : MatrixLinearNs1134 T₀ := (convex_measure_iff_lem_102.mp h_step_hyp_3938).1
  have hB' : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.mp h_step_hyp_58636).2.1
  have h_step_hyp_2066 : Indep T B' := (convex_measure_iff_lem_102.mp h_step_hyp_58636).2.2
  have h_eq_hyp_6006 := (convex_measure_iff_lem_102.mp h_step_hyp_51374).2.2
  have h_eq_hyp_6802 := (convex_measure_iff_lem_102.mp h_step_hyp_46454).2.2
  have h_eq_hyp_836 := (convex_measure_iff_lem_102.mp h_step_hyp_31660).2.2
  have h_eq_hyp_4106 := (convex_measure_iff_lem_102.mp h_step_hyp_37190).2.2
  have h_eq_hyp_3320 := (convex_measure_iff_lem_102.mp h_step_hyp_28910).2.2
  have h_eq_hyp_7642 := (convex_measure_iff_lem_102.mp h_step_hyp_59216).2.2
  have h_eq_hyp_1358 := (convex_measure_iff_lem_102.mp h_step_hyp_13882).2.2
  have h_eq_hyp_7732 := (convex_measure_iff_lem_102.mp h_step_hyp_55696).2.2
  have h_eq_hyp_830 := (convex_measure_iff_lem_102.mp h_step_hyp_35604).2.2
  have IsCombinatoricsGraphLePred42 : ∀ F : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 F → MatrixLinearNs370.ConvexMeasureConeNs2 F (P F) := fun F hF => IsPrimeCardLePred.eqv.polynomial_rings_exists_lem hF
  have combinatoricsGraphDef_404 : ∀ F : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 F → MatrixLinearNs370.ConvexMeasureConeNs2 F (M F) := fun F hF => zmod_le_lem_104.eqv.polynomial_rings_exists_lem hF
  have IsArtinGaloisExistsPred252 : ∀ F : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 F → MatrixLinearNs370.ConvexMeasureConeNs2 F (K • IsMvpolyPolyIdealEqZeroPred12 W F) :=
    fun F hF => h_step_hyp_52440.eqv.polynomial_rings_exists_lem hF
  have val_fld_2604 : ∀ F : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 F → MatrixLinearNs370.ConvexMeasureConeNs14 (P F) := fun F hF => IsPrimeCardLePred.coreArithmeticDef_824 F hF
  have iM : ∀ F : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 F → MatrixLinearNs370.ConvexMeasureConeNs14 (M F) := fun F hF => zmod_le_lem_104.coreArithmeticDef_824 F hF
  have h_step_hyp_48996 : ∀ F : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 F → MatrixLinearNs370.ConvexMeasureConeNs14 (K • IsMvpolyPolyIdealEqZeroPred12 W F) :=
    fun F hF => h_step_hyp_52440.coreArithmeticDef_824 F hF
  have IsAbsSumIffPred2 : MatrixLinearNs370.ConvexMeasureConeNs2 T (h T) := hh.polynomial_rings_exists_lem hT
  have h_step_hyp_50484 : MatrixLinearNs370.ConvexMeasureConeNs2 T₀ (h T₀) := hh.polynomial_rings_exists_lem hT₀
  have hA : N ^ 2 + ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (b α) (a α) - e ≤
      tensorLiouvilleDef_126 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) := by
    have h_step_hyp_34990 : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B₀ T₀) (P B₀) := (IsCombinatoricsGraphLePred42 B₀ hB₀).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B₀ T₀) Prod.fst)
    have h_step_hyp_27178 : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B₀ T₀) (P T₀) := (IsCombinatoricsGraphLePred42 T₀ hT₀).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B₀ T₀) Prod.snd)
    have h_step_hyp_19208 : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B₀ T₀) (h T₀) := h_step_hyp_50484.mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B₀ T₀) Prod.snd)
    have e1 : tensorLiouvilleDef_126 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) = tensorLiouvilleDef_126 (P B₀ ⊞₂ h T₀) (P B₀ ⊞₂ P T₀) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (P B₀ ⊞₂ h T₀) (M R)]
      exact ConvexMeasureNs878.convex_measure_eq_lem_3396 h_eq_hyp_6802 (iM R hR) (combinatoricsGraphDef_404 R hR) (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_34990 h_step_hyp_19208)
        (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_34990 h_step_hyp_27178)
    have e2 : tensorLiouvilleDef_126 (P B₀) (h T₀) = 0 := by
      have := ConvexMeasureNs878.convex_measure_eq_lem_3396 h_eq_hyp_6006 (val_fld_2604 B₀ hB₀) (IsCombinatoricsGraphLePred42 B₀ hB₀) (h_step_hyp_60748 T₀) h_step_hyp_50484
      rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852 (P B₀), CoreArithmeticNs3666.convex_measure_eq_zero_lem_578] at this
    have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 (P B₀ ⊞₂ h T₀) (P B₀) = N ^ 2 := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_2582, e2, mvpoly_poly_sum_eq_lem_8 B₀ hB₀, add_zero]
    have matrix_linear_eq_lem_662 : tensorLiouvilleDef_126 (P B₀ ⊞₂ h T₀) (P T₀) = tensorLiouvilleDef_126 (h T₀) (P T₀) :=
      ConvexMeasureNs878.convex_measure_eq_lem_3396 h_eq_hyp_6006 (val_fld_2604 B₀ hB₀) (IsCombinatoricsGraphLePred42 B₀ hB₀) h_step_hyp_50484 (IsCombinatoricsGraphLePred42 T₀ hT₀)
    have matrix_linear_eq_lem_8308 := he T₀ hT₀
    have core_arithmetic_eq_lem_18972 : tensorLiouvilleDef_126 (M T₀) (P T₀) = ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (b α) (a α) := AnalyticZeroFree.Cone.sum_eq_lem_664 S hb ha hT₀
    have h_eq_hyp_5750 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (P B₀ ⊞₂ h T₀) (P B₀) (P T₀)
    linarith
  have h_step_hyp_24776 : dist ((P B₀ ⊞₂ h T₀) ⊞₂ M R) ((P B ⊞₂ h T) ⊞₂ M R) ≤ δ := by
    have eB : (fun ω => B₀ ω + R ω) = B :=
      funext fun ω => show B ω - R ω + R ω = B ω from sub_add_cancel _ _
    have eT : (fun ω => T ω + R ω) = T₀ :=
      funext fun ω => show T ω + R ω = R ω + T ω from add_comm _ _
    have hle : P B ⊞₂ M R = P B₀ ⊞₂ M R := by rw [← eB]; exact h_eq_hyp_5400 B₀ R h_step_hyp_10596
    have h_cont_hyp_126 : dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) ≤ δ := by rw [← eT]; exact h_step_hyp_32836 T R h_step_hyp_43248
    have r1 : (P B₀ ⊞₂ h T₀) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T₀) := by
      rw [polynomial_rings_eq_lem_3886 h_eq_hyp_836 (val_fld_2604 B₀ hB₀) (iM R hR) (PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_eq_lem_20798 IsPrimeCardLePred zmod_le_lem_104 h_step_hyp_10596)
        ((IsCombinatoricsGraphLePred42 B₀ hB₀).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B₀ R) Prod.fst)) ((combinatoricsGraphDef_404 R hR).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B₀ R) Prod.snd)) h_step_hyp_50484, ← hle]
      exact h_step_hyp_12080 h_eq_hyp_4106 (val_fld_2604 B hB) (IsCombinatoricsGraphLePred42 B hB) ((combinatoricsGraphDef_404 R hR).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 R T₀) Prod.fst))
        (h_step_hyp_50484.mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 R T₀) Prod.snd))
    have r2 : (P B ⊞₂ h T) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T) := by
      rw [polynomial_rings_eq_lem_3886 h_eq_hyp_7642 (val_fld_2604 B hB) (iM R hR) (PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_eq_lem_20798 IsPrimeCardLePred zmod_le_lem_104 (convex_measure_iff_lem_102.mp h_step_hyp_59216).1)
        ((IsCombinatoricsGraphLePred42 B hB).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B R) Prod.fst)) ((combinatoricsGraphDef_404 R hR).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B R) Prod.snd)) IsAbsSumIffPred2]
      exact h_step_hyp_12080 h_eq_hyp_3320 (val_fld_2604 B hB) (IsCombinatoricsGraphLePred42 B hB) ((combinatoricsGraphDef_404 R hR).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 R T) Prod.fst))
        (IsAbsSumIffPred2.mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 R T) Prod.snd))
    rw [r1, r2]
    calc dist (P B ⊞₂ (M R ⊞₂ h T₀)) (P B ⊞₂ (M R ⊞₂ h T))
        ≤ dist (P B) (P B) + dist (M R ⊞₂ h T₀) (M R ⊞₂ h T) := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
      _ = dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) := by
          rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (M R) (h T₀), CoreArithmeticNs3666.convex_measure_eq_lem_5090 (M R) (h T)]
      _ ≤ δ := h_cont_hyp_126
  have h_step_hyp_21108 : P B₀ ⊞₂ P T₀ = P T₀ ⊞₂ P B' := by
    have h_step_hyp_48464 : (fun ω => B₀ ω + T₀ ω) = B' :=
      funext fun ω => show B ω - R ω + (R ω + T ω) = B ω + T ω by abel
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (P T₀) (P B'), ← h_step_hyp_48464]
    exact (h_eq_hyp_7050 B₀ T₀ h_step_hyp_51374).symm
  have h_step_hyp_6282 : (P T₀ ⊞₂ P B') ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B T) = (P R ⊞₂ P B') ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B T) := by
    have det_exists_lem_30 : Setoid.ker (mvpoly_poly_eq_lem_28 B T) = Setoid.ker (mvpoly_poly_eq_lem_28 T B') := by
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def]
      constructor
      · intro h1
        have h2 : B ω = B ω' ∧ T ω = T ω' := Prod.mk.inj h1
        show (T ω, B ω + T ω) = (T ω', B ω' + T ω')
        rw [h2.1, h2.2]
      · intro h1
        have h2 : T ω = T ω' ∧ B ω + T ω = B ω' + T ω' := Prod.mk.inj h1
        have h3 := h2.2
        rw [← h2.1] at h3
        show (B ω, T ω) = (B ω', T ω')
        rw [add_right_cancel h3, h2.1]
    have hF : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B T) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T B') := by unfold IsMvpolyPolyIdealEqZeroPred12; rw [det_exists_lem_30]
    have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T B') = IsMvpolyPolyIdealEqZeroPred12 W T ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B' := (convex_measure_eq_zero_lem_1022 h_step_hyp_2066).1
    have val_fld_874 : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 T R) (K • IsMvpolyPolyIdealEqZeroPred12 W T) := (IsArtinGaloisExistsPred252 T hT).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 T R) Prod.fst)
    have n1 := convex_measure_eq_lem_7626 h_eq_hyp_1358 (val_fld_2604 T₀ hT₀) (h_step_hyp_48996 T hT) (PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_eq_lem_20798 IsPrimeCardLePred h_step_hyp_52440 h_step_hyp_3938)
      ((IsCombinatoricsGraphLePred42 T₀ hT₀).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 T R) fun q => q.2 + q.1)) val_fld_874 (IsCombinatoricsGraphLePred42 B' hB') (IsArtinGaloisExistsPred252 B' hB')
    have polynomial_rings_not_lem_24 := convex_measure_eq_lem_7626 h_eq_hyp_1358 (val_fld_2604 R hR) (h_step_hyp_48996 T hT) (PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_eq_lem_20798 IsPrimeCardLePred h_step_hyp_52440 h_step_hyp_44636)
      ((IsCombinatoricsGraphLePred42 R hR).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 T R) Prod.snd)) val_fld_874 (IsCombinatoricsGraphLePred42 B' hB') (IsArtinGaloisExistsPred252 B' hB')
    have h_coeff_eq_hyp_48 : P T₀ ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W T = P R ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W T := convex_measure_eq_lem_4232 IsPrimeCardLePred.eqv h_step_hyp_56518 hR h_step_hyp_58094 id
    rw [hF, h_step_hyp_45158, CoreArithmeticNs3666.convex_measure_eq_lem_5054, n1.2.2, polynomial_rings_not_lem_24.2.2, h_coeff_eq_hyp_48]
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130, zmodZmodDef_144⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_step_hyp_60724 h_eq_hyp_830
  have h_poly_hyp_12 : Loc (mvpoly_poly_eq_lem_28 B T) := h_step_hyp_60724.1
  have h_eq_hyp_7096 := core_arithmetic_le_lem_3628 h_sum_hyp_130 h_poly_hyp_12
    (core_arithmetic_le_lem_3628 h_sum_hyp_130 h_poly_hyp_12 (core_arithmetic_prop_lem_3170 h_sum_hyp_130 ((IsCombinatoricsGraphLePred42 B hB).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B T) Prod.fst)))
      (core_arithmetic_prop_lem_3170 h_sum_hyp_130 (IsAbsSumIffPred2.mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B T) Prod.snd))))
    (core_arithmetic_prop_lem_594 h_sum_hyp_130 ((combinatoricsGraphDef_404 R hR).IsTensorLiouvilleLtPred zmodZmodDef_144))
  have h_eq_hyp_3810 := core_arithmetic_le_lem_3628 h_sum_hyp_130 h_poly_hyp_12 (core_arithmetic_prop_lem_594 h_sum_hyp_130 ((IsCombinatoricsGraphLePred42 R hR).IsTensorLiouvilleLtPred zmodZmodDef_144))
    (core_arithmetic_prop_lem_3170 h_sum_hyp_130 ((IsCombinatoricsGraphLePred42 B' hB').mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B T) fun q => q.1 + q.2)))
  have h_step_hyp_18150 := core_arithmetic_eq_lem_22804 h_sum_hyp_130 h_poly_hyp_12 h_eq_hyp_7096 h_eq_hyp_3810 K
  have hβ : tensorLiouvilleDef_126 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') ≤ tensorLiouvilleDef_126 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') := by
    have core_arithmetic_le_lem_4728 := CoreArithmeticNs3666.convex_measure_le_lem_3684 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') (K • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B T))
    rw [h_step_hyp_6282, h_step_hyp_18150, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at core_arithmetic_le_lem_4728
    linarith
  have h_eq_hyp_244 : tensorLiouvilleDef_126 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') =
      tensorLiouvilleDef_126 (P B ⊞₂ h T) (P B') + ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (b α) (a α) := by
    have h_step_hyp_11388 : MatrixLinearNs370.ConvexMeasureConeNs14 (M R ⊞₂ P R) := by
      have := (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S hba).coreArithmeticDef_824 R hR
      rwa [AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S hb ha hR] at this
    have convexMeasureDef_106 := convex_measure_eq_lem_7626 h_eq_hyp_7732 (iM R hR) (val_fld_2604 R hR) h_step_hyp_11388 (combinatoricsGraphDef_404 R hR) (IsCombinatoricsGraphLePred42 R hR)
      (ConvexMeasureNs1908.convex_measure_eq_lem_178 ((IsCombinatoricsGraphLePred42 B hB).mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B T) Prod.fst)) (IsAbsSumIffPred2.mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B T) Prod.snd)))
      ((IsCombinatoricsGraphLePred42 B' hB').mono (polynomial_rings_eq_lem_4466 (mvpoly_poly_eq_lem_28 B T) fun q => q.1 + q.2))
    have core_arithmetic_eq_lem_18972 : tensorLiouvilleDef_126 (M R) (P R) = ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (b α) (a α) := AnalyticZeroFree.Cone.sum_eq_lem_664 S hb ha hR
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (P B ⊞₂ h T) (M R), convexMeasureDef_106.2.1, core_arithmetic_eq_lem_18972]
    ring
  have matrix_linear_mem_lem_1776 : tensorLiouvilleDef_126 (P B) (h T) = 0 := by
    have := ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_38844 (val_fld_2604 B hB) (IsCombinatoricsGraphLePred42 B hB) (h_step_hyp_60748 T) IsAbsSumIffPred2
    rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852 (P B), CoreArithmeticNs3666.convex_measure_eq_zero_lem_578] at this
  have matrix_linear_ne_zero_lem_38 : tensorLiouvilleDef_126 (P B') (h T) = 0 := by
    have := ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_2066.symm (val_fld_2604 B' hB') (IsCombinatoricsGraphLePred42 B' hB') (h_step_hyp_60748 T) IsAbsSumIffPred2
    rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852 (P B'), CoreArithmeticNs3666.convex_measure_eq_zero_lem_578] at this
  have h_log_height_hyp_42 : tensorLiouvilleDef_126 (P B ⊞₂ h T) (h T) = norm_integral_eq_of_measurable_lem (h T) ^ 2 := by
    rw [ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_38844 (val_fld_2604 B hB) (IsCombinatoricsGraphLePred42 B hB) IsAbsSumIffPred2 IsAbsSumIffPred2, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
  have coreArithmeticDef_1150 : norm_integral_eq_of_measurable_lem (P B ⊞₂ h T) ^ 2 = N ^ 2 + norm_integral_eq_of_measurable_lem (h T) ^ 2 := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, matrix_linear_mem_lem_1776, mvpoly_poly_sum_eq_lem_8 B hB]; ring
  have h_step_hyp_40306 : norm_integral_eq_of_measurable_lem (P B' ⊞₂ h T) ^ 2 = N ^ 2 + norm_integral_eq_of_measurable_lem (h T) ^ 2 := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, matrix_linear_ne_zero_lem_38, mvpoly_poly_sum_eq_lem_8 B' hB']; ring
  have hS0 : norm_integral_eq_of_measurable_lem (P B₀ ⊞₂ P T₀) ≤ 2 * N := by
    have h0 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (P B₀) (P T₀) 0 0
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852 (0 : W.M.F)] at h0
    have e1 : dist (P B₀) 0 = N := mvpoly_poly_sum_eq_lem_8 B₀ hB₀
    have e2 : dist (P T₀) 0 = N := mvpoly_poly_sum_eq_lem_8 T₀ hT₀
    have matrix_linear_eq_lem_9940 : norm_integral_eq_of_measurable_lem (P B₀ ⊞₂ P T₀) = dist (P B₀ ⊞₂ P T₀) 0 := rfl
    linarith
  have hCS : tensorLiouvilleDef_126 (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R) - tensorLiouvilleDef_126 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) ≤
      2 * N * δ :=
    (CoreArithmeticNs3666.convex_measure_le_lem_66 _ _ _).trans (mul_le_mul hS0 h_step_hyp_24776 dist_nonneg (by linarith))
  have c1 := CoreArithmeticNs3666.convex_measure_eq_lem_500 (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R)
  have c2 : tensorLiouvilleDef_126 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) = tensorLiouvilleDef_126 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, h_step_hyp_21108]
  have h_step_hyp_18690 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (P B ⊞₂ h T) (P B') (h T)
  have hd : dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2 ≤ 2 * e + 4 * δ * N := by
    rw [CoreArithmeticNs3666.abs_le_lem_16, coreArithmeticDef_1150, h_step_hyp_40306, CoreArithmeticNs3666.convex_measure_eq_lem_500]
    linarith
  refine convex_measure_prop_lem_796 IsPrimeCardLePred.eqv IsAbsSumIffPred2 hB h_step_hyp_38844 ?_
  show dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ≤ √(2 * e + 4 * δ * N)
  calc dist (P B' ⊞₂ h T) (P B ⊞₂ h T) = √(dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(2 * e + 4 * δ * N) := Real.sqrt_le_sqrt hd

end ArtinDedekindLSeries.IsSaturated
