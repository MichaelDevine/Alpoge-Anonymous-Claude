module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs28
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_log_prime_lem_4 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T MatrixLinearNs540 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (convexMeasureDef_462 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, ConvexMeasureNs1910 n (b i)) (h_step_hyp_1058 : 1 ≤ MatrixLinearNs540)
    (val_fld_3706 : ∀ i m μ, (b i m μ : ℝ) ≤ MatrixLinearNs540) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), convexMeasureDef_462) m μ ≤ b (none, convexMeasureDef_462) m μ ∧
      b (none, convexMeasureDef_462) (m + 1) μ ≤ b (some (.inr j), convexMeasureDef_462) m μ) {k : ℕ} (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≠ 0 → μ ≤ MatrixLinearNs540 ∧
      2 * μ / k ≤ (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ∧
      (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (val_fld_5684 : ∀ v, dist (w.zmodZmodDef P (z v))
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.zmodZmodDef P x)
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.zmodZmodDef P (z v)) s) (w.zmodZmodDef P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * MatrixLinearNs540 * T + k * e := by
  classical
  have := (w.core P).dense
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have hij : ((none, convexMeasureDef_462) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), convexMeasureDef_462) := by simp
  set x' : ℤ → (w.core P).W'.M.F := zmodDef_344 (w.sys P h7) n b E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_step_hyp_51838 : OnePoint.infty ∉ N := by
    simp [hN]
  have h_le_hyp_5542 : 0 < MatrixLinearNs540 := by linarith
  have hw := core_arithmetic_prop_of_log_card_lem_28 (w.sys P h7) b N w.matrix_linear_mem_lem_64 hT hn hij hcard hb val_fld_3706 hsupp hint h_step_hyp_51838 (hNcard ▸ hk)
    (fun m μ hd => ⟨(val_fld_2332 m μ hd).1, by rw [hNcard]; exact (val_fld_2332 m μ hd).2.1, (val_fld_2332 m μ hd).2.2⟩) h_le_hyp_5542 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, h_step_hyp_14234⟩ := hw
  have h_inj_hyp_216 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have h_ncard_lt_hyp : ∀ t : ℤ, w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).convexMeasureDef_4 (x' t) := by
    intro t
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 w.combinatoricsGraphDef_32 P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩)
  have e1 : dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.zmodZmodDef P (z v)) s)
      (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) s) ≤ k * e₁ := by
    unfold IsConvexMeasureExistsPred82
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v core_arithmetic_eq_lem_15176
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← h_ncard_lt_hyp]
          exact val_fld_5684 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) s)
      ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' s)) ≤ 2 * MatrixLinearNs540 * T := by
    rw [← convex_measure_eq_of_inj_zmod_lem_4 (w.core P) c h_inj_hyp_216, (w.core P).convex_measure_eq_lem_1636.dist_eq,
      combinatorics_graph_eq_of_zmod_lem_4 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := h_step_hyp_14234 s
    rwa [hNcard] at h
  have matrix_linear_eq_lem_9940 : dist ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' s)) (w.zmodZmodDef P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).convexMeasureDef_4 (x' s) := by
      simp only [Core.convexMeasureDef_4]
      exact ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ _ _
    rw [hi, CombinatoricsGraphNs232.matrix_linear_eq_lem_886, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, ← h_ncard_lt_hyp]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.zmodZmodDef P (z v)) s) (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) s) +
        dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) s) ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' s)) (w.zmodZmodDef P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * MatrixLinearNs540 * T + k * e := by linarith

end AnalyticZeroFree.Field.Quantitative
