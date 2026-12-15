module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart25

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_ne_of_prime_lem_2 (w : CombinatoricsGraphNs232 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun o α => E α o) ∧
      ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have IsConvexMeasureExistsPred82 : Loc (fun _ : towerBound => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : towerBound => ()) := by
    refine ⟨hX.1, IsConvexMeasureExistsPred82, fun c z => ?_⟩
    cases z
    simp [card_abs_prod_le_lem]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_exists_hyp_268, h_le_hyp_1350, -, hpr⟩ := zmod_exists_lem_30 w (β := β) hX IsConvexMeasureExistsPred82 hind hP hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_step_hyp_48842 : CoreArithmeticNs118 (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α => (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_le_hyp_1350.comp h_step_hyp_48842
  · refine le_trans ?_ (hpr α)
    unfold card_abs_prod_le_lem
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o))
    rw [heq, h_exists_hyp_268]

theorem CombinatoricsGraphNs232.sum_eq_of_prime_zmod_lem_2 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α))
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n B E) ^ 2 = ∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) n (A α) (B α) := by
  exact w.combinatoricsGraphDef_32.sum_eq_of_prime_zmod_lem_2 hP hA hB hE

end AnalyticZeroFree.Field.Quantitative
