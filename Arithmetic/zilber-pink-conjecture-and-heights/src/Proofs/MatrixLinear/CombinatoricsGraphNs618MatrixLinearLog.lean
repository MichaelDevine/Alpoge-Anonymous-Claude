module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1628
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeLe84
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolySum
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixPrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

theorem matrix_linear_prop_of_log_card_lem_4 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    (prop_fld_806 : 100 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (he₁ : e₁ ≤ MatrixLinearNs540)
    (prop_fld_186 : MatrixLinearNs540 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120)
    (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) (hV : ∀ α, Loc (V α))
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (hτ : 0 ≤ τ) (prop_fld_1744 : τ ≤ h_step_hyp_28944) (card_fld : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_hyp_28944 ≤ 1 / 2)
    (hc : Function.Injective c) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734)
    (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T) (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T) (h_le_hyp_10942 : V none = core_arithmetic_iff_lem_206 X)
    (h_step_hyp_53970 : ∀ a, IsConvexMeasureEqPred184 (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁) :
    ∃ y : w.A.M.F, w.A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs836 y (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧
      dist y (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 T₁) ≤ 3 ∧
      norm_integral_eq_of_measurable_lem y ^ 2 ≤ coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ h_step_hyp_7600 : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ v : Fin k, h_step_hyp_7600.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_step_hyp_7600.z v.castSucc = D.z v) → (∀ v : Fin k, h_step_hyp_7600.R v.castSucc = D.R v) →
        h_step_hyp_7600.g (Fin.last k) = matrixDef_26 OnePoint.infty → h_step_hyp_7600.z (Fin.last k) = y →
        h_step_hyp_7600.R (Fin.last k) = IsLogCardNeZeroPred MatrixLinearNs540 T →
        2 * k * (hi * sumDef_352 n (fun b' : σ₁ => b (some (.inr b'))) +
            sumIntegralDef_2 n (b none) (b (some (.inr j)))) - coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          norm_integral_eq_of_measurable_lem (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have hgi : matrixMatrixDef_262 ℚ !![(0 : ℤ), 1; -1, 0] = matrixDef_26 (OnePoint.infty : OnePoint ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matrixMatrixDef_262, matrixDef_26, Matrix.map_apply]
  have hdi : (!![(0 : ℤ), 1; -1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hsi : (matrixMatrixDef_2 !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ Real.exp (T ^ 2) := by
    have h1 : matrixMatrixDef_2 !![(0 : ℤ), 1; -1, 0] ≤ 1 := by
      unfold matrixMatrixDef_2
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨a, b⟩ := q
      fin_cases a <;> fin_cases b <;> simp
    exact (by exact_mod_cast h1 : (matrixMatrixDef_2 !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ 1).trans (Real.one_le_exp (sq_nonneg T))
  have hri : ∀ P : Nat.Primes, mvpolyPolySumDef_34 !![(0 : ℤ), 1; -1, 0] (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P))) = 0 := by
    intro P; simp [mvpolyPolySumDef_34, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_step_hyp_58838 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective
      (Fin.snoc (α := fun _ => OnePoint (PrimeZmodPrimeStruct P)) (CombinatoricsGraphNs730.primePrimeDef_10 P c) OnePoint.infty) := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω prop_fld_2334 le_rfl fun P _ hP => ?_
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp [CombinatoricsGraphNs730.primePrimeDef_10] at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [CombinatoricsGraphNs730.primePrimeDef_10] at huv
      | cast v =>
        simp only [Fin.snoc_castSucc, CombinatoricsGraphNs730.primePrimeDef_10] at huv
        have h1 : (c u : PrimeZmodPrimeStruct P) = (c v : PrimeZmodPrimeStruct P) := OnePoint.coe_injective huv
        congr 1
        apply hP
        have hu : (c u : PrimeZmodPrimeStruct P) = algebraMap (ZMod P) (PrimeZmodPrimeStruct P) (c u : ZMod P) := by simp
        have core_arithmetic_eq_lem_15176 : (c v : PrimeZmodPrimeStruct P) = algebraMap (ZMod P) (PrimeZmodPrimeStruct P) (c v : ZMod P) := by simp
        rw [hu, core_arithmetic_eq_lem_15176] at h1
        exact (algebraMap (ZMod P) (PrimeZmodPrimeStruct P)).injective h1
  have h_eq_hyp_9514 := prime_spectrum_ideal_norm_exists_of_log_sum_lem w b V none (some (.inr j)) c D val_fld_5822 schemes_curves_mem_lem_272 diff_on_diff_exists_lem_8 hg hR hfin hD prop_fld_166 val_fld_5684 _ hdi hsi
    (fun _ => OnePoint.infty) hri h_step_hyp_58838 hε hΛ
  clear hΛ
  have h_le_hyp_14672 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have prop_fld_734 : ε < 1 := by
    by_contra h
    push_neg at h
    have : (5 : ℝ) ≤ k + 2 := by linarith
    nlinarith
  have h_le_hyp_7030 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩) prop_fld_734
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hB0 : 0 ≤ B := (w.d.convex_measure_eq_zero_lem_348 (hfin ⟨0, core_arithmetic_exists_lem_758⟩)).trans (hD ⟨0, core_arithmetic_exists_lem_758⟩)
  have h3 := h_le_hyp_470.1
  have hT₁ : Loc T₁ := Loc.convex_measure_eq_lem_7476 h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_le_hyp_970 : H T₁ ≤ 3 * T := by
    have h1 : H T₁ ≤ H (fun ω => (X ω, T₀ ω, T₁ ω)) :=
      log_card_sum_le_lem_82 h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [MatrixLinearNs1134.H h_le_hyp_470] at h1
    refine h1.trans ?_
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card h_step_hyp_47426 * Fintype.card h_step_hyp_44734)).eq_or_lt with h0 | h0
    · have : ((N : ℝ) * ((Fintype.card h_step_hyp_47426 : ℝ) * Fintype.card h_step_hyp_44734)) = 0 := by
        push_cast at h0; rw [← h0]; ring
      rw [this, Real.log_zero]; linarith
    · push_cast at h0
      have hpos : (0 : ℝ) < N * ((Fintype.card h_step_hyp_47426 : ℝ) * Fintype.card h_step_hyp_44734) := mul_pos h_le_hyp_1950 h0
      rw [Real.log_le_iff_le_exp hpos]
      have matrix_linear_eq_lem_9940 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [matrix_linear_eq_lem_9940]
      have h_deriv_hyp_28 : (0 : ℝ) ≤ Fintype.card h_step_hyp_47426 := Nat.cast_nonneg _
      have h_eq_hyp_8490 : (0 : ℝ) ≤ Fintype.card h_step_hyp_44734 := Nat.cast_nonneg _
      exact mul_le_mul hN (mul_le_mul h_mem_hyp_3464 h_exp_card_le_hyp_4 h_eq_hyp_8490 (Real.exp_pos T).le) (mul_nonneg h_deriv_hyp_28 h_eq_hyp_8490) (Real.exp_pos T).le
  obtain ⟨y, hfy, h_lt_hyp_560, h_step_hyp_13630, hdy, h_step_hyp_38010, hny⟩ :=
    prime_le_lem_84 w hT prop_fld_806 (hlo.trans hlh) hhi hT₁ (by linarith)
  have h_le_hyp_6338 : 0 ≤ coreArithmeticDef_1238 MatrixLinearNs540 T h_step_hyp_28944 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold coreArithmeticDef_1238 coreArithmeticDef_620; positivity
  refine ⟨y, hfy, h_lt_hyp_560, hdy, ?_, ?_⟩
  · unfold coreArithmeticDef_1628
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by positivity
    linarith
  intro h_step_hyp_7600 h_mem_hyp_16 h_step_hyp_12788 h_step_hyp_34740 hgl h_log_height_finrank_le_hyp h_step_hyp_27298
  have h_step_hyp_55500 : (h_step_hyp_7600.R (Fin.last k) : ℝ) ≤ R := by
    rw [h_step_hyp_27298]; unfold IsLogCardNeZeroPred
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ MatrixLinearNs540 ^ 2 * T ^ 2 by positivity)
    linarith only [h1, prop_fld_186]
  have h_discr_eq_hyp_4 : w.d.D (h_step_hyp_7600.z (Fin.last k)) ≤ B + R := by
    rw [h_log_height_finrank_le_hyp]
    have h_le_hyp_9770 : 10000 ≤ MatrixLinearNs540 * T := by nlinarith only [prop_fld_806, hT]
    have h1 : hi * T ≤ MatrixLinearNs540 * T := mul_le_mul_of_nonneg_right hhi (by linarith only [hT])
    have h2 : MatrixLinearNs540 ≤ MatrixLinearNs540 * T := by nlinarith only [prop_fld_806, hT]
    have h3 : 10000 * (MatrixLinearNs540 * T) ≤ (MatrixLinearNs540 * T) * (MatrixLinearNs540 * T) :=
      mul_le_mul_of_nonneg_right h_le_hyp_9770 (by linarith only [h_le_hyp_9770])
    have h4 : (MatrixLinearNs540 * T) * (MatrixLinearNs540 * T) = MatrixLinearNs540 ^ 2 * T ^ 2 := by ring
    linarith only [h_step_hyp_13630, h1, h2, h3, h4, h_le_hyp_9770, hhi, prop_fld_186, hB0]
  obtain ⟨P, h_step_hyp_36616, h_inj_hyp_216, h_step_hyp_42818, h_step_hyp_37070, mvpoly_poly_ideal_exists_lem_42, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ :=
    h_eq_hyp_9514 h_step_hyp_7600 h_mem_hyp_16 h_step_hyp_12788 h_step_hyp_34740 (hgl.trans hgi.symm) h_step_hyp_55500 (by rw [h_log_height_finrank_le_hyp]; exact hfy) h_discr_eq_hyp_4
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hinj : Function.Injective fun v => (c v : ZMod P) := by
    intro u v huv
    have h1 : (c u : PrimeZmodPrimeStruct P) = (c v : PrimeZmodPrimeStruct P) := by
      have hu : (c u : PrimeZmodPrimeStruct P) = algebraMap (ZMod P) (PrimeZmodPrimeStruct P) (c u : ZMod P) := by simp
      have core_arithmetic_eq_lem_15176 : (c v : PrimeZmodPrimeStruct P) = algebraMap (ZMod P) (PrimeZmodPrimeStruct P) (c v : ZMod P) := by simp
      rw [hu, core_arithmetic_eq_lem_15176]; exact congrArg _ huv
    have h2 := h_inj_hyp_216 (a₁ := u.castSucc) (a₂ := v.castSucc) (by simp [CombinatoricsGraphNs730.primePrimeDef_10, primeDef_136, h1])
    exact Fin.castSucc_injective _ h2
  have hnd : CombinatoricsGraphNs730.primeDef_256 P c =
      Fin.snoc (α := fun _ => OnePoint (PrimeZmodPrimeStruct P)) (CombinatoricsGraphNs730.primePrimeDef_10 P c) OnePoint.infty := by
    funext v
    induction v using Fin.lastCases with
    | last => simp [CombinatoricsGraphNs730.primeDef_256]
    | cast v => simp [CombinatoricsGraphNs730.primeDef_256]
  exact CombinatoricsGraphNs730.artin_galois_prop_of_prime_inj_lem_2 w j b V c D P h_step_hyp_36616 hT (hn P h_step_hyp_36616) hcard hb prop_fld_806 val_fld_3706 he₁ hsupp prop_fld_2134 hint hk
    val_fld_2332 hlo hlh hhi hV h_step_hyp_42818 hτ prop_fld_1744 card_fld h_le_hyp_7030 hinj h_step_hyp_37070 X T₀ T₁ h_le_hyp_470 hN h_mem_hyp_3464 h_exp_card_le_hyp_4 h_le_hyp_10942 h_step_hyp_53970 hV₁ y (h_step_hyp_38010 P) h_step_hyp_7600 h_step_hyp_12788 h_log_height_finrank_le_hyp
    (fun z hz => by rw [hnd] at hz ⊢; exact polynomial_rings_le_of_mvpoly_poly_lem_152 z hz _) (fun z hz => mvpoly_poly_ideal_exists_lem_42 z hz _)

end AnalyticZeroFree
