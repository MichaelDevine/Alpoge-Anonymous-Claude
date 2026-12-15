module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod206
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphNs282
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticZmodPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

theorem convex_measure_prop_of_inj_zmod_lem_4 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ} (h_step_hyp_14122 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) {y : Fin k → W.M.F}
    (hy : ∀ i, ConvexMeasureConeNs2 Z (y i)) (s : ℤ) :
    IsConvexMeasureExistsPred82 p u (fun i => (primeZmodDef_20 S n a (fun ω => E₁ ω + (u i : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n c E₂) ⊞₂ y i) s =
      (k : ℝ≥0) • (primeZmodDef_20 S n (a - IsCardLePred66 k a c) (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂
        primeZmodDef_20 S n (c + IsCardLePred66 k a c) E₂) ⊞₂ IsConvexMeasureExistsPred82 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := CoreArithmeticNs2200.inj_eq_lem_146 (p := p) hu
  have hcard : (CoreArithmeticNs2200.convexMeasureDef_14 p u).card = k := CoreArithmeticNs2200.card_zmod_eq_lem_24 hu
  have hw : ∀ i, y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) (CoreArithmeticNs2200.coreArithmeticDef_22 p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a (m + 1) μ ≤ c m μ := fun m μ hμ => (hac m μ hμ).2
  rw [CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => zmodDef_164 S n a c E₁ E₂ v ⊞₂
    y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) v)) (fun i => by rw [hw i, zmod_eq_lem_412 S ha hc hint hE]) s]
  have hk' : 3 ≤ (CoreArithmeticNs2200.convexMeasureDef_14 p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = c m μ ∨
      (2 * μ / (CoreArithmeticNs2200.convexMeasureDef_14 p u).card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ CoreArithmeticNs2200.convexMeasureDef_14 p u, ConvexMeasureConeNs2 Z (y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) v)) := by
    intro v core_arithmetic_eq_lem_15176
    simp only [CoreArithmeticNs2200.convexMeasureDef_14, Finset.mem_image, Finset.mem_univ, true_and] at core_arithmetic_eq_lem_15176
    obtain ⟨i, rfl⟩ := core_arithmetic_eq_lem_15176
    rw [hw i]
    exact hy i
  have hcs := convex_measure_prop_of_card_zmod_lem_4 S hW ha hc hac hk' hd' hE h_step_hyp_14122 hyw (CoreArithmeticNs2200.coreArithmeticDef_22 p s)
  obtain ⟨ha', hc', hi'⟩ := card_mem_lem_24 (N := CoreArithmeticNs2200.convexMeasureDef_14 p u) hW ha hc hac hk' hd'
  rw [hcard] at hcs ha' hc' hi'
  rw [hcs, ← CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) v)) hw s]
  congr 2
  unfold zmodDef_164 convexMeasureDef_462
  rw [convex_measure_eq_of_zmod_lem_286 S (a - _), convex_measure_eq_of_zmod_lem_286 S (c + _)]
  change zmodDef_164 S n (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - IsCardLePred66 k a c m)) (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m + IsCardLePred66 k a c m))
    E₁ E₂ (CoreArithmeticNs2200.coreArithmeticDef_22 p s) = _
  rw [zmod_eq_lem_412 S ha' hc' (fun m μ hμ => (hi' m μ hμ).2) hE s, convex_measure_eq_of_zmod_lem_286 S (a - _), convex_measure_eq_of_zmod_lem_286 S (c + _)]
  rfl

theorem convex_measure_prop_of_inj_zmod_lem_2 (hW : IsConvexMeasureIffPred8) (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hF : MatrixLinearNs1134 F) {Δ : Type} {Z : towerBound → Δ} (h_step_hyp_14122 : Indep F Z) {y : Fin k → W.M.F} (hy : ∀ i, ConvexMeasureConeNs2 Z (y i)) (s : ℤ) :
    IsConvexMeasureExistsPred82 p u (fun i => ideal_mem_of_mvpoly_poly_lem S n A (fun ω => Function.update (F ω) α (F ω α + (u i : ZMod (p ^ n)) * F ω γ)) ⊞₂ y i) s =
      (k : ℝ≥0) • ideal_mem_of_mvpoly_poly_lem S n (Function.update (Function.update A α (A α - IsCardLePred66 k (A α) (A γ))) γ
          (A γ + IsCardLePred66 k (A α) (A γ))) (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)) ⊞₂
        IsConvexMeasureExistsPred82 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := CoreArithmeticNs2200.inj_eq_lem_146 (p := p) hu
  have hcard : (CoreArithmeticNs2200.convexMeasureDef_14 p u).card = k := CoreArithmeticNs2200.card_zmod_eq_lem_24 hu
  have hw : ∀ i, y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) (CoreArithmeticNs2200.coreArithmeticDef_22 p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α (m + 1) μ ≤ A γ m μ := fun m μ hμ => (hac m μ hμ).2
  rw [CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => ideal_mem_of_mvpoly_poly_lem S n A (fun ω => Function.update (F ω) α
      (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) v))
    (fun i => by rw [hw i, zmod_eq_lem_52 S hA hF hαγ hint]) s]
  have hk' : 3 ≤ (CoreArithmeticNs2200.convexMeasureDef_14 p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α m μ = A γ m μ ∨
      (2 * μ / (CoreArithmeticNs2200.convexMeasureDef_14 p u).card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ CoreArithmeticNs2200.convexMeasureDef_14 p u, ConvexMeasureConeNs2 Z (y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) v)) := by
    intro v core_arithmetic_eq_lem_15176
    simp only [CoreArithmeticNs2200.convexMeasureDef_14, Finset.mem_image, Finset.mem_univ, true_and] at core_arithmetic_eq_lem_15176
    obtain ⟨i, rfl⟩ := core_arithmetic_eq_lem_15176
    rw [hw i]
    exact hy i
  have hN : ∀ v ∈ CoreArithmeticNs2200.convexMeasureDef_14 p u, v ≠ OnePoint.infty := by
    intro v core_arithmetic_eq_lem_15176
    simp only [CoreArithmeticNs2200.convexMeasureDef_14, Finset.mem_image, Finset.mem_univ, true_and] at core_arithmetic_eq_lem_15176
    obtain ⟨i, rfl⟩ := core_arithmetic_eq_lem_15176
    exact OnePoint.coe_ne_infty _
  obtain ⟨ha', hc', hi'⟩ := card_mem_lem_24 (N := CoreArithmeticNs2200.convexMeasureDef_14 p u) hW (hA α) (hA γ) hac hk' hd'
  rw [convex_measure_prop_of_card_zmod_lem_18 S hW hA hαγ hac hk' hd' hN hF h_step_hyp_14122 hyw (s : ZMod p),
    ← CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => y (Function.invFun (fun i => CoreArithmeticNs2200.coreArithmeticDef_22 p (u i)) v)) hw s]
  rw [hcard] at ha' hc' hi'
  rw [hcard]
  have hB := convex_measure_eq_lem_2256 (a' := A α - IsCardLePred66 k (A α) (A γ))
    (c' := A γ + IsCardLePred66 k (A α) (A γ)) hA hαγ ha' hc'
  congr 2
  rw [convex_measure_eq_of_zmod_lem_362 S hαγ _ _ (fun ω => Function.update (F ω) α
      (absZmodDef_14 (fun ω' => F ω' α) (fun ω' => F ω' γ) ((s : ZMod p) : OnePoint (ZMod p)) ω)),
    convex_measure_eq_of_zmod_lem_362 S hαγ _ _ (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)),
    zmod_eq_lem_52 S hB hF hαγ (fun m μ hμ => by simpa [Function.update_of_ne hαγ] using (hi' m μ hμ).2) s]

end AnalyticZeroFree.Cone
