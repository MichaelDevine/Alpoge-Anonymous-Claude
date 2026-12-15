module

public import Proofs.ConvexMeasure.CoreArithmeticNs2728SumExists126
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CombinatoricsGraphAbs
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CoreArithmeticNs2728
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field CombinatoricsGraphNs48

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem card_ne_of_zmod_lem (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : towerBound → convexMeasureDef_696 D q} {Y : towerBound → convexMeasureDef_696 D N} {W : towerBound → convexMeasureDef_696 D M} (hY : MatrixLinearNs1134 Y)
    (hX' : ∀ ω, X' ω = X ω + zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y ω)) -
      zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    card_abs_prod_le_lem (fun ω => X' ω ≠ coreArithmeticDef_818 b (X ω) (-(π * core_arithmetic_iff_lem_206 b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ coreArithmeticDef_818 b (X ω) (-(π * core_arithmetic_iff_lem_206 b (W ω))) → ∃ j, N - M ≤ (Y ω j).val := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra hno
    push_neg at hno
    apply coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_15176 : ∀ j, (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
      intro j
      have hW : (W ω j).val < M := ZMod.val_lt _
      have hlt := hno j
      have hsum : (Y ω j).val + (W ω j).val < N := by omega
      have h_le_hyp_8788 : (W ω j).val < N := by omega
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_le_hyp_8788]
      exact hsum
    have hiv : core_arithmetic_iff_lem_206 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = core_arithmetic_iff_lem_206 b (Y ω) + core_arithmetic_iff_lem_206 b (W ω) := by
      simp only [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, core_arithmetic_eq_lem_15176, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hneg : zmodDef_370 b q (-(π * core_arithmetic_iff_lem_206 b (W ω))) = -zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (W ω)) := by
      rw [← ideal_iff_lem_4, map_neg, ideal_iff_lem_4]
    rw [hX' ω, hiv, mul_add, combinatorics_graph_eq_lem_3650, coreArithmeticDef_818, hneg]
    abel
  have hY' : ∀ j, MatrixLinearNs1134 fun ω => Y ω j := fun j => ((convex_measure_iff_lem_316 (E := fun j ω => Y ω j)).1 hY).1 j
  calc card_abs_prod_le_lem _ ≤ card_abs_prod_le_lem (fun ω => ∃ j, N - M ≤ (Y ω j).val) := ConvexMeasureNs2150.zmod_le_lem_32 key
    _ ≤ ∑ j, card_abs_prod_le_lem (fun ω => N - M ≤ (Y ω j).val) := sum_exists_lem_126 (fun j ω => N - M ≤ (Y ω j).val)
    _ ≤ ∑ _j : D, τ := by
        apply Finset.sum_le_sum
        intro j _
        have hMN : N - (N - M) ≤ M := by omega
        calc card_abs_prod_le_lem _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 (hY' j) _
          _ ≤ (M : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN.le
              exact_mod_cast hMN
          _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM
    _ = (Fintype.card D : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem zmod_ne_lem_76 {h n : ℕ} [NeZero h] [NeZero n] [NeZero (n * h ^ 2)] [NeZero (h * n)]
    {V₀ : towerBound → convexMeasureDef_696 D (h ^ 2)} {H : towerBound → convexMeasureDef_696 D h} {Lt Y₀ : towerBound → convexMeasureDef_696 D n} (hH : MatrixLinearNs1134 H) :
    card_abs_prod_le_lem (fun ω => (fun j => (((V₀ ω j).val * n + (Y₀ ω j).val : ℕ) : ZMod (n * h ^ 2)) +
             ((((((H ω j).val * n + (Lt ω j).val : ℕ) : ZMod (h * n)) - (((Y₀ ω j).val : ℕ) : ZMod (h * n))).val : ℕ) :
               ZMod (n * h ^ 2))) ≠
      fun j => (((V₀ ω j + (((H ω j).val : ℕ) : ZMod (h ^ 2))).val * n + (Lt ω j).val : ℕ) : ZMod (n * h ^ 2))) ≤
      (Fintype.card D : ℝ) / h := by
  have gen : ∀ f g : towerBound → convexMeasureDef_696 D (n * h ^ 2),
      card_abs_prod_le_lem (fun ω => f ω ≠ g ω) ≤ ∑ j, card_abs_prod_le_lem (fun ω => f ω j ≠ g ω j) := fun f g =>
    (ConvexMeasureNs2150.zmod_le_lem_32 fun ω hfg => Function.ne_iff.mp hfg).trans
      (sum_exists_lem_126 (fun j ω => f ω j ≠ g ω j))
  have h_lt_hyp_1960 : ∀ j, MatrixLinearNs1134 fun ω => H ω j := fun j => ((convex_measure_iff_lem_316 (E := fun j ω => H ω j)).1 hH).1 j
  refine (gen _ _).trans ?_
  calc ∑ j, _ ≤ ∑ _j : D, (1 : ℝ) / h := by
        apply Finset.sum_le_sum
        intro j _
        exact ConvexMeasureNs2150.zmod_ne_lem_92 (D := n) (V₀ := fun ω => V₀ ω j) (L := fun ω => Lt ω j)
          (Y₀ := fun ω => Y₀ ω j) (h_lt_hyp_1960 j)
    _ = (Fintype.card D : ℝ) / h := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end AnalyticZeroFree.Field.CoreArithmeticNs2728
