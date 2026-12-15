module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def mvpolyPolyDef_60 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]

theorem zmod_prop_lem_22 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ₀ τ' : ℝ}
    {E : σ → towerBound → ZMod m} {V V' : σ → towerBound → ℤ} (hE : CombinatoricsGraphNs150 τ E V) {i j : σ} (hij : i ≠ j) (u : ℤ)
    (h_step_hyp_47150 : card_abs_prod_le_lem (fun ω => V' i ω ≠ V i ω + u * V j ω) ≤ τ₀) (hV' : ∀ α, α ≠ i → V' α = V α)
    (hτ : 2 * τ + τ₀ ≤ τ') (h_le_hyp_8702 : 0 ≤ τ) : CombinatoricsGraphNs150 τ' (zmodZmodDef_24 E i j (u : ZMod m)) V' := by
  obtain ⟨hU, hpr⟩ := hE
  have h_step_hyp_15398 : 0 ≤ τ₀ := le_trans (CombinatoricsGraphNs104.convex_measure_le_lem_3616 _) h_step_hyp_47150
  refine ⟨?_, fun α => ?_⟩
  · have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (mvpolyPolyDef_60 i j hij (u : ZMod m))
    convert h using 1
    funext ω α
    by_cases hα : α = i
    · subst hα; simp [zmodZmodDef_24, mvpolyPolyDef_60]
    · simp [zmodZmodDef_24, mvpolyPolyDef_60, Function.update_of_ne hα]
  · by_cases hα : α = i
    · subst hα
      have hsub : {ω | zmodZmodDef_24 E α j (u : ZMod m) α ω ≠ matrixLinearDef_666 m (V' α) ω} ⊆
          ({ω | E α ω ≠ matrixLinearDef_666 m (V α) ω} ∪ {ω | E j ω ≠ matrixLinearDef_666 m (V j) ω}) ∪
            {ω | V' α ω ≠ V α ω + u * V j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply hω
        simp only [zmodZmodDef_24, Function.update_self, matrixLinearDef_666] at h1 h2 ⊢
        rw [h1, h2, h3]
        push_cast
        ring
      calc card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E α j (u : ZMod m) α ω ≠ matrixLinearDef_666 m (V' α) ω)
          ≤ CoreArithmeticInjNs2.real (({ω | E α ω ≠ matrixLinearDef_666 m (V α) ω} ∪ {ω | E j ω ≠ matrixLinearDef_666 m (V j) ω}) ∪
              {ω | V' α ω ≠ V α ω + u * V j ω}) := MeasureTheory.measureReal_mono hsub
        _ ≤ CoreArithmeticInjNs2.real ({ω | E α ω ≠ matrixLinearDef_666 m (V α) ω} ∪ {ω | E j ω ≠ matrixLinearDef_666 m (V j) ω}) +
              CoreArithmeticInjNs2.real {ω | V' α ω ≠ V α ω + u * V j ω} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (CoreArithmeticInjNs2.real {ω | E α ω ≠ matrixLinearDef_666 m (V α) ω} + CoreArithmeticInjNs2.real {ω | E j ω ≠ matrixLinearDef_666 m (V j) ω}) +
              CoreArithmeticInjNs2.real {ω | V' α ω ≠ V α ω + u * V j ω} := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
            gcongr
            · exact hpr α
            · exact hpr j
            · exact h_step_hyp_47150
        _ ≤ τ' := by linarith
    · have h1 : zmodZmodDef_24 E i j (u : ZMod m) α = E α := by
        simp [zmodZmodDef_24, Function.update_of_ne hα]
      rw [h1, hV' α hα]
      exact (hpr α).trans (by linarith)

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) n a fun ω α => E α ω) := by
  simp only [CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, CombinatoricsGraphNs232.cone_2, dite_eq_left, h, Cone.ideal_mem_of_mvpoly_poly_lem]
  rw [convex_measure_eq_lem_4208]

end AnalyticZeroFree
