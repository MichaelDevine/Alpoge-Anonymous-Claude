module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodEqPrime
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1274
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart52
import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem core_arithmetic_prop_of_log_card_lem_14 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540)
    (E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    dist (zmodDef_6 p N (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.ideal_mem_of_mvpoly_poly_lem S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * MatrixLinearNs540 * T := by
  have coeff_ne_zero_of_val_lem : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, zmodDef_344 S n b E none (some (.inr j)) s = Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold zmodDef_344 zmodZmodDef_24
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (val_fld_2332 m μ h0).2
  have h_step_hyp_11682 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v core_arithmetic_eq_lem_15176 h => h_step_hyp_51838 (h ▸ core_arithmetic_eq_lem_15176)
  have IsConvexMeasureExistsPred82 : Indep (fun ω α => E α ω) (fun _ : towerBound => ()) := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_eq_lem_6748 hE.1
  have hy : ∀ v ∈ N, ConvexMeasureConeNs2 (fun _ : towerBound => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _
  have hL : ∀ r, zmodDef_6 p N (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) r =
      zmodDef_6 p N (fun v => Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω => Function.update
        (fun α => E α ω) none (absZmodDef_14 (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.convex_measure_eq_lem_7684 N r fun v core_arithmetic_eq_lem_15176 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd core_arithmetic_eq_lem_15176 h_step_hyp_51838
    | coe w =>
      rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]
      show zmodDef_344 S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.IsCardLePred66 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have h_step_hyp_26934 : zmodDef_6 p N (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.ideal_mem_of_mvpoly_poly_lem S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.ConvexMeasureNs2224.convex_measure_prop_of_card_zmod_lem_48 S hW hb coeff_ne_zero_of_val_lem hac hk hd h_step_hyp_11682 hE IsConvexMeasureExistsPred82 hy).trans ?_
    rw [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  have hA : ∀ β, ConvexMeasureNs1910 n (A' β) := convex_measure_prop_lem_1274 hW hb coeff_ne_zero_of_val_lem hk hsupp hac hd
  have hU : MatrixLinearNs1134 fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.ConvexMeasureNs2224.zmod_eq_lem_1170 hE _ _
  have key := Cone.sum_eq_lem_2412 S hA hb hU
  have h_coeff_eq_hyp_48 := convex_measure_prop_of_log_lem_12 hW hT hn hb coeff_ne_zero_of_val_lem hk hhi hac val_fld_2332 hlo hlh
  rw [h_step_hyp_26934, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.ideal_mem_of_mvpoly_poly_lem S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at h_coeff_eq_hyp_48
  exact h_coeff_eq_hyp_48

end AnalyticZeroFree.Field
