module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ConvexMeasureNs272

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_prop_of_prime_lem_46 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.ConvexMeasureNs74 ω S n a β q B e) :
    w.ConvexMeasureNs74 ω S n a β q' B e := by
  subst hq
  exact h

theorem convex_measure_eq_of_prime_lem_18 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (h_step_hyp_6698 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n s) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.ConvexMeasureNs74 ω S n s β (fun p => q (h_step_hyp_6698.symm p)) B e) :
    w.ConvexMeasureNs74 ω S n (fun P x => s P (h_step_hyp_6698 x)) β q B e := by
  intro X hX
  have hX' : MatrixLinearNs1134 (fun o (p : Fin A × Fin A) => X (h_step_hyp_6698.symm p) o) :=
    AnalyticZeroFree.ConvexMeasureNs272.convex_measure_eq_lem_2334 hX (Equiv.piCongrLeft' (fun x => convexMeasureDef_696 w.D (q x)) h_step_hyp_6698)
  have h2 := (h (fun p => X (h_step_hyp_6698.symm p)) hX').tensor_liouville_eq_of_matrix_lem hst h_step_hyp_6698.symm
  have hV : ((fun p o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X (h_step_hyp_6698.symm p) o)) ∘ h_step_hyp_6698.symm.symm) =
      fun x o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X x o) := by
    funext x
    have key : ∀ y, y = x → (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X y o)) = fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X x o) := by
      rintro y rfl; rfl
    exact key _ (h_step_hyp_6698.symm_apply_apply x)
  have ha : (fun P => s P ∘ h_step_hyp_6698.symm.symm) = fun P x => s P (h_step_hyp_6698 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem exp_le_lem_550 {w : CombinatoricsGraphNs232 L} {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) :
    0 ≤ AnalyticZeroFree.ConvexMeasureNs272.core_arithmetic_eq_lem_258 g Lp m (m * wd) ∧
      AnalyticZeroFree.ConvexMeasureNs272.core_arithmetic_eq_lem_258 g Lp m (m * wd) ≤ AnalyticZeroFree.ConvexMeasureNs272.core_arithmetic_eq_lem_258 g Lp m ((m : ℝ) ^ 2 * wd) ∧
      g.convexMeasureDef_266 Lp / 2 * Real.exp (((AnalyticZeroFree.ConvexMeasureNs272.core_arithmetic_eq_lem_258 g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
        coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  exact AnalyticZeroFree.ConvexMeasureNs272.exp_le_lem_550 hR.1

end ConvexMeasureNs272

end AnalyticZeroFree.Field.Quantitative
