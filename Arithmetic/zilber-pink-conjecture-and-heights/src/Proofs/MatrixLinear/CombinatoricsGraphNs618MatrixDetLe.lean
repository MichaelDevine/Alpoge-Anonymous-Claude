module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEq292
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph482

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem matrix_det_le_of_zmod_lem {n : ℕ} (E₁ E₂ : towerBound → ZMod (p ^ n)) : Cone.ConvexMeasureNs2250 E₁ E₂ OnePoint.infty E₂ E₁ := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => ?_⟩
  · simp [Matrix.det_fin_two]
  · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
  · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
  · simp [absZmodDef_14]

open Classical in
theorem matrix_linear_prop_of_log_card_lem_6 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] (X : towerBound → ZMod M) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734)
    (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T) (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (hV : V none = core_arithmetic_iff_lem_206 X)
    (h_step_hyp_53970 : ∀ a, Loc (V (some (.inl a))) ∧ IsConvexMeasureEqPred184 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (hE : CombinatoricsGraphNs150 τ E V) :
    let x := zmodDef_344 S n b E none (some (.inr j))
    ∀ r, norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 x) r) ^ 2 + 2 * N.card * (hi * sumPrimeDef_6 p n (fun b' : σ₁ => b (some (.inr b'))) +
        sumIntegralDef_4 p n (b none) (b (some (.inr j)))) - coreArithmeticDef_1238 MatrixLinearNs540 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert OnePoint.infty N) (Function.update (IsPrimeExistsPred20 x) OnePoint.infty (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W T₁)) r) ^ 2 := by
  intro x r
  obtain ⟨E', Δ, Z, h_exp_le_hyp_114, IsConvexMeasureExistsPred82, hA, h1, h2⟩ := CoreArithmeticNs3182.combinatorics_graph_prop_of_log_card_lem_16 S j b N hW hT hn hcard hb val_fld_3706 hsupp h_step_hyp_51838 hk hlo hlh hhi hτ h_eq_hyp_2388
    X T₀ T₁ h_le_hyp_470 hM h_mem_hyp_3464 h_exp_card_le_hyp_4 V hV h_step_hyp_53970 hV₁ E hE
  have hnum := CoreArithmeticNs3182.convex_measure_prop_of_log_card_lem_62 (T := T) (MatrixLinearNs540 := MatrixLinearNs540) (lo := lo) (hi := hi) j b N hW hT hn hb val_fld_3706 hsupp hint hk val_fld_2332
    hlo hlh hhi
  have hint' : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ :=
    fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · left
      have : (b none m μ : ℝ) = b (some (.inr j)) m μ := by linarith
      exact_mod_cast this
    · right
      exact (val_fld_2332 m μ h0).2
  have hex := core_arithmetic_prop_of_card_zmod_lem S none (some (.inr j)) b N hW (by simp) hb hint' hd h_step_hyp_51838 hk E' h_exp_le_hyp_114 h_step_hyp_51838
    (matrix_det_le_of_zmod_lem (E' none) (E' (some (.inr j)))) IsConvexMeasureExistsPred82
    ((Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁)))) (by simp) (by simp)
    (by
      intro α hα
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
      obtain ⟨b', hb', rfl⟩ := hα
      obtain ⟨Δ', Z', h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := hA b' hb'
      exact ⟨Δ', Z', h_eq_hyp_8490, h_eq_hyp_9622, h2'⟩)
    hi.toNNReal r
  have hsum : ∑ α ∈ (Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁))),
      Cone.mass_2 p n (b α) = ∑ b' ∈ Finset.univ.filter (· ≠ j), Cone.mass_2 p n (b (some (.inr b'))) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    congr 1
    ext b'
    simp
  rw [hsum] at hex
  rw [CoreArithmeticNs3182.core_arithmetic_eq_of_zmod_lem_118] at hex ⊢
  rw [CoreArithmeticNs3182.core_arithmetic_eq_of_zmod_lem_118] at hex ⊢
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by linarith
  have hφ : 0 ≤ coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have val_fld_6406 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have val_fld_2436 : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    positivity
  have h_le_hyp_9770 : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    have : (1 : ℝ) ≤ 1 + N.card ^ 2 * coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
      have : 0 ≤ (N.card : ℝ) ^ 2 * coreArithmeticDef_620 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by positivity
      linarith
    calc MatrixLinearNs540 ^ 2 * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := by gcongr
      _ = MatrixLinearNs540 ^ 2 * T ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  simp only [coreArithmeticDef_1238]
  linarith

end AnalyticZeroFree
