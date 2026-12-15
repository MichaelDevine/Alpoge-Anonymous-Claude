module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart59
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure710
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.convex_measure_prop_of_prime_disjoint_lem_2 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {Γ Γ' : Type} {Z : towerBound → Γ} {X' : towerBound → Γ'} (h_step_hyp_45868 : Loc Z)
    (h_poly_hyp_12 : Loc X') (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I)) (hZ' : IsConvexMeasureEqPred184 (IsPrimeLePred116 I) Z) (hX : IsConvexMeasureEqPred184 X' (IsPrimeLePred116 I')) (hX' : IsConvexMeasureEqPred184 (IsPrimeLePred116 I') X')
    {Θ witt_fld : Type} [Fintype Θ] [Fintype witt_fld] {F F' : towerBound → σ → ZMod ((P : ℕ) ^ n)} {Q : towerBound → Θ} {Q' : towerBound → witt_fld}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q'))) {η₁ : ℝ}
    (h₁ : dist (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (mvpoly_poly_eq_lem_28 F Q)) ≤ η₁)
    (h₁' : dist (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' X') (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (mvpoly_poly_eq_lem_28 F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (h_step_hyp_15398 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, card_abs_prod_le_lem (fun o => F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, card_abs_prod_le_lem (fun o => F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.ideal_mem_of_mvpoly_poly_lem P n A (fun α o => F o α + F' o α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂
        T • convexMeasureDef_424 (w.A.res P) I) ⊞₂ θ • convexMeasureDef_424 (w.A.res P) I')
      (w.ideal_mem_of_mvpoly_poly_lem P n (fun α i μ => min (A α i μ) θ) (fun α o => F o α) ⊞₂
        w.ideal_mem_of_mvpoly_poly_lem P n (fun α i μ => A α i μ - θ) (fun α o => F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * artinGaloisDef_72 (2 * τ') (n * Real.log P)) := by
  have h_ne_zero_hyp_1504 : MatrixLinearNs1134 F := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 hU).1).1
  have h_step_hyp_1598 : MatrixLinearNs1134 F' := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 hU).2.1).1
  have h_measurable_hyp_14 : ∀ α, ConvexMeasureNs1910 n (fun i μ => min (A α i μ) θ) := fun α =>
    ⟨fun m => (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ => min_le_right _ _⟩,
      fun m μ => min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, ConvexMeasureNs1910 n (fun i μ => A α i μ - θ) := fun α =>
    ⟨fun m => ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ => tsub_le_self.trans (h_lt_hyp_82 α m μ)⟩,
      fun m μ => tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := convex_measure_prop_of_log_card_lem_52 (w.sys P hP) h_measurable_hyp_14 (ϱ := ϱ)
    (fun α i μ => (min_le_left _ _).trans (h_lt_hyp_82 α i μ)) h_ne_zero_hyp_1504 h_step_hyp_45868 h_step_hyp_15398 hτ₁ hf
  have h₂' := convex_measure_prop_of_log_card_lem_52 (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ => tsub_le_self.trans (h_lt_hyp_82 α i μ)) h_step_hyp_1598 h_poly_hyp_12 h_step_hyp_15398 hτ₁ hf'
  have key := convex_measure_prop_of_disjoint_zmod_lem (w.sys P hP) hA (θ := θ) (fun α μ _ => hT α μ) hd IsConvexMeasureExistsPred82 hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w P hP, CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w P hP, CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w P hP,
    ← (w.core P).convex_measure_iff_lem_276 h_poly_hyp_12, ← (w.core P).convex_measure_iff_lem_276 h_step_hyp_45868, ← abs_mem_lem_372 (w.core P) I, ← abs_mem_lem_372 (w.core P) I',
    ← (w.core P).convex_measure_eq_zero_lem_566, ← (w.core P).convex_measure_eq_zero_lem_566, ← (w.core P).convex_measure_eq_zero_lem_566, ← (w.core P).convex_measure_eq_zero_lem_566,
    ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510,
    ← (w.core P).convex_measure_eq_lem_510, (w.core P).convex_measure_eq_lem_1636.dist_eq]
  exact key

end AnalyticZeroFree
