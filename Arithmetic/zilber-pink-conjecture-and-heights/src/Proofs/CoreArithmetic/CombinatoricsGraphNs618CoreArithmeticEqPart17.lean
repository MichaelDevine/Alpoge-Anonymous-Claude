module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrimePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1002
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs3182
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem core_arithmetic_eq_of_zmod_lem_118 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z r) = norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N z) := by
  unfold zmodDef_6 Cone.zmodDef_324
  rw [convex_measure_ne_lem_92 p _ _ (linear_recurrence_le_lem p r)]


open Classical in
theorem core_arithmetic_prop_of_log_card_lem_20 (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (h_le_hyp_5542 : 0 ≤ MatrixLinearNs540)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (E E'' : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (h_step_hyp_398 : MatrixLinearNs1134 fun ω α => E'' α ω)
    (h_coeff_eq_hyp_48 : ∀ (s : ZMod (p ^ n)) α, card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E none (some (.inr j)) s α ω ≠
      zmodZmodDef_24 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ)
    (N' : Finset (OnePoint (ZMod p))) (u : W.M.F) (hu : norm_integral_eq_of_measurable_lem u ≤ 2 * MatrixLinearNs540 * T) :
    norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N' (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) OnePoint.infty u)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N' (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E'' none (some (.inr j)))) OnePoint.infty u))
              ^ 2 + 16 * N'.card ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * τ with hε
  set φ := coreArithmeticDef_620 ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have h_ne_zero_hyp_34 : 0 ≤ φ := Real.sqrt_nonneg _
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_lt_hyp_82 : ∀ α, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, b α 0 μ ≤ MatrixLinearNs540.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_le_hyp_5542]; exact val_fld_3706 α 0 μ
  have h_step_hyp_30140 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * coreArithmeticDef_620 ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T := by
      rw [Real.sqrt_le_left val_fld_2864]; nlinarith
    have h2 : coreArithmeticDef_620 ε (n * Real.log p) ≤ φ := by
      simp only [hφ, coreArithmeticDef_620]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) val_fld_2864
  have hdist : ∀ s : ℤ, dist (zmodDef_344 S n b E none (some (.inr j)) s) (zmodDef_344 S n b E'' none (some (.inr j)) s) ≤
      4 * MatrixLinearNs540 * T * φ := by
    intro s
    have := convex_measure_le_of_zmod_lem_22 S b hb h_lt_hyp_82 (i := none) (j := some (.inr j)) (by simp) hE h_step_hyp_398 hε0 (by linarith) h_coeff_eq_hyp_48 s
    rw [Real.coe_toNNReal _ h_le_hyp_5542] at this
    calc _ ≤ _ := this
      _ ≤ 4 * MatrixLinearNs540 * (T * φ) := by gcongr
      _ = _ := by ring
  have h_step_hyp_16176 : ∀ (E₀ : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)), (MatrixLinearNs1134 fun ω α => E₀ α ω) → ∀ s : ℤ,
      norm_integral_eq_of_measurable_lem (zmodDef_344 S n b E₀ none (some (.inr j)) s) ≤ MatrixLinearNs540 * T := by
    intro E₀ h_step_hyp_40588 s
    have hu := core_arithmetic_eq_of_prime_zmod_lem_6 (i := none) (j := some (.inr j)) (by simp) h_step_hyp_40588 (s : ZMod (p ^ n))
    have := Cone.log_card_le_lem_150 S hb h_lt_hyp_82 hu
    rw [Real.coe_toNNReal _ h_le_hyp_5542] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_le_hyp_5542)
    rw [Real.sqrt_le_left val_fld_2864]
    have : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) val_fld_2864
    nlinarith
  set z := Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) OnePoint.infty u with hz
  set h_step_hyp_54474 := Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E'' none (some (.inr j)))) OnePoint.infty u with h_step_hyp_31188
  have h_diff_hyp_86 : ∀ v, dist (z v) (h_step_hyp_54474 v) ≤ 4 * MatrixLinearNs540 * T * φ := by
    intro v
    cases v with
    | infty => simp [hz, h_step_hyp_31188]; positivity
    | coe w =>
      simp only [hz, h_step_hyp_31188, Function.update_of_ne (OnePoint.coe_ne_infty w), IsPrimeExistsPred20]
      exact hdist _
  have h_mem_hyp_3560 : ∀ v, norm_integral_eq_of_measurable_lem (z v) + norm_integral_eq_of_measurable_lem (h_step_hyp_54474 v) ≤ 4 * MatrixLinearNs540 * T := by
    intro v
    cases v with
    | infty => simp [hz, h_step_hyp_31188]; linarith
    | coe w =>
      simp only [hz, h_step_hyp_31188, Function.update_of_ne (OnePoint.coe_ne_infty w), IsPrimeExistsPred20]
      change norm_integral_eq_of_measurable_lem (zmodDef_344 S n b E none (some (.inr j)) (w.val : ℤ)) +
        norm_integral_eq_of_measurable_lem (zmodDef_344 S n b E'' none (some (.inr j)) (w.val : ℤ)) ≤ _
      have := h_step_hyp_16176 E hE (w.val : ℤ)
      have := h_step_hyp_16176 E'' h_step_hyp_398 (w.val : ℤ)
      have : 0 ≤ MatrixLinearNs540 * T := mul_nonneg h_le_hyp_5542 val_fld_2864
      linarith
  have key := sum_le_of_zmod_lem_26 N' z h_step_hyp_54474 OnePoint.infty
  rw [core_arithmetic_eq_of_zmod_lem_118, core_arithmetic_eq_of_zmod_lem_118] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_step_hyp_54474 v) ≤ N'.card * (4 * MatrixLinearNs540 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_diff_hyp_86 v
  have det_eq_lem_132 : ∑ v ∈ N', (norm_integral_eq_of_measurable_lem (z v) + norm_integral_eq_of_measurable_lem (h_step_hyp_54474 v)) ≤ N'.card * (4 * MatrixLinearNs540 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_mem_hyp_3560 v
  have h_ne_zero_hyp_1336 : 0 ≤ ∑ v ∈ N', dist (z v) (h_step_hyp_54474 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul hs1 det_eq_lem_132 (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [mvpoly_poly_tot_deg_le_lem_206, key]

open Classical in
theorem core_arithmetic_eq_of_zmod_lem_194 {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : towerBound → Γ₁} {R : towerBound → Γ} {Z₀ : towerBound → Θ}
    (hT : Loc T) (h_step_hyp_18228 : MatrixLinearNs1134 R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, ConvexMeasureConeNs2 Z₀ (z v))
    (h_le_hyp_10418 : IsConvexMeasureEqPred184 T Z₀) (t : ℝ≥0) :
    norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 (insert w N) (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 (insert w N) (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T R)))) ^ 2 := by
  rw [← core_arithmetic_eq_of_zmod_lem_118 _ _ w, ← core_arithmetic_eq_of_zmod_lem_118 _ _ w]
  unfold zmodDef_6
  have h_le_hyp_9900 : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p w ∉ N.map (linear_recurrence_le_lem p) := by rw [Finset.mem_map']; exact hw
  have h_val_hyp_268 : ∀ v ∈ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), ConvexMeasureConeNs2 Z₀ (z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [ConvexMeasureFrameNs.zmod_mem_lem_34]; exact hfix v' hv'
  have key := core_arithmetic_prop_of_prime_lem_102 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
    h_le_hyp_9900 hT h_step_hyp_18228 hi h_val_hyp_268 h_le_hyp_10418 t (linear_recurrence_le_lem p w)
  have mvpoly_poly_coeff_eq_lem_106 : (insert w N).map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) = insert (linear_recurrence_le_lem p w) (N.map (linear_recurrence_le_lem p)) := Finset.map_insert _ w N
  have val_fld_5684 : ∀ u : W.M.F, ∀ v ∈ insert (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p w) (N.map (linear_recurrence_le_lem p)),
      Function.update z w u (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) =
        Function.update (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (linear_recurrence_le_lem p w) u v := by
    intro u v core_arithmetic_eq_lem_15176
    rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · simp [ConvexMeasureFrameNs.zmod_mem_lem_34]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
      have coeff_ne_zero_of_val_lem : v' ≠ w := by rintro rfl; exact hw hv'
      rw [ConvexMeasureFrameNs.zmod_mem_lem_34, Function.update_of_ne coeff_ne_zero_of_val_lem, Function.update_of_ne, ConvexMeasureFrameNs.zmod_mem_lem_34]
      exact fun h => coeff_ne_zero_of_val_lem ((linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective h)
  rw [mvpoly_poly_coeff_eq_lem_106, convex_measure_eq_zero_lem_892 p _ _ _ _ (val_fld_5684 _), convex_measure_eq_zero_lem_892 p _ _ _ _ (val_fld_5684 _), ← key]
  rw [(convex_measure_eq_zero_lem_1022 (W := W) hTR).1, convex_measure_eq_lem_5054]

end AnalyticZeroFree.CoreArithmeticNs3182
