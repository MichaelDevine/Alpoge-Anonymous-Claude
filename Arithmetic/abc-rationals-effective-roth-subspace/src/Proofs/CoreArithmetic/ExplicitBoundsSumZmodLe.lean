import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44

open scoped NNReal
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

def IsSumZmodLePred4 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n),
  ∀ P ∈ primeDef_146 W.scale,
  ZmodZmodStruct (W.IsAbsExistsPred204 P) (ackermannBound W.scale W.logDef_68) (IsPrimeSumMemPred W.scale W.logDef_68)
    (IsConvexMeasureLePred94 W.val_fld_1092 W.scale) ∧
  MatrixLinearNs1650.PolynomialRingsNs34 (W.prime_eq_fld P) (MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.scale) W.logDef_68) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), MatrixLinearNs1134 (fun ω α => E α ω) →
    dist (W.prime_eq_fld P E a) (W.IsAbsExistsPred204 P E a) ≤ W.coreArithmeticDef_684 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), MatrixLinearNs1134 (fun ω α => E α ω) →
    W.IsAbsExistsPred204 P (fun α ω => β α * E α ω) a = W.IsAbsExistsPred204 P E a

theorem core_arithmetic_eq_lem_19582 : IsSumZmodLePred4 := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, h_measurable_hyp_16, -⟩ := W.val_fld_4452.IsAbsExistsPred204
  have h_eq_hyp_7156 := (h_measurable_hyp_16 P hlo hhi).2
  have h_eq_hyp_8800 := W.coreArithmeticDef_1396 P hlo hhi
  refine ⟨?_, h_eq_hyp_8800.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [h_eq_hyp_7156]
    exact sum_mem_lem_720 _ _ (log_le_lem_1144 W.val_fld_4452.abs_le_lem_2164) fun x hx =>
      ⟨(W.val_fld_4452.mem x hx).1, (W.val_fld_4452.mem x hx).2.trans convex_measure_le_lem_3932⟩
  · refine (h_eq_hyp_8800.sum_ne_zero_of_abs_lem E a hE).trans_eq ?_
    rw [CoreArithmeticNs2022.coreArithmeticDef_684]
    push_cast
    ring
  · rw [h_eq_hyp_7156]
    exact (𝒥 P hlo hhi).unit E _ β hE

end ExplicitBounds
