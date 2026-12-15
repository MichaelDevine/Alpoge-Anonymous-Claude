module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLog
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLePart4
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureNePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

private def matrixDetDef_34 {A : MatrixLinearNs110} {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) (g : Matrix (Fin 2) (Fin 2) ℚ) (diff_det_eq_of_matrix_lem_6 : g.det ≠ 0)
    (hap : ∀ v, D.g v 0 0 * g 0 1 ≠ D.g v 0 1 * g 0 0) (z : A.M.F) (R : ℕ) (hz : ConvexMeasureNs836 z R) :
    ConvexMeasureNs2026.Data2 A.M (k + 1) where
  g := Fin.lastCases g D.g
  det v := by
    induction v using Fin.lastCases with
    | last => simpa using diff_det_eq_of_matrix_lem_6
    | cast v => simpa using D.det v
  IsMatrixLePred24 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast v' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h
        exact hap v' (by linear_combination -h)
    | cast v =>
      induction v' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hap v
      | cast v' =>
        simp only [Fin.lastCases_castSucc]
        exact D.IsMatrixLePred24 fun h => hvv' (by rw [h])
  z := Fin.lastCases z D.z
  R := Fin.lastCases R D.R
  int v := by
    induction v using Fin.lastCases with
    | last => simpa using hz
    | cast v => simpa using D.int v

private theorem sum_le_lem_238 {A : MatrixLinearNs110} {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := by
  let D' : ConvexMeasureNs2026.Data2 A.M k :=
    { g := D.g, det := D.det, IsMatrixLePred24 := D.IsMatrixLePred24, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_iff_lem_104 }
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = 0 := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, D']
  have hm : mass_2 (A.M.Sub Unit) = 1 := MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ≤ 0 := by
    have h := WittSubspaceNs838.matrix_linear_le_lem_668 (D'.convex_measure_eq_lem_882 hp)
    rwa [h_eq_hyp_1778, Nat.cast_zero] at h
  have h_eq_hyp_8354 : (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [D'.sum_eq_lem_2154 hp]
    simp [D', FilteredRingGrading.convex_measure_eq_zero_lem_854]
  have hsq := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) = 0 := by
    have hc0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = 0 := le_antisymm h_mem_hyp_3636 (convex_measure_eq_zero_lem_728 _)
    rw [hc0, h_eq_hyp_8354] at hsq
    have h2 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := ConvexMeasureNs2026.sum_le_lem_754 D D' rfl p hp
  calc norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) + norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) := MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_3882 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := rfl

private theorem matrix_linear_le_of_exp_prime_lem {A : MatrixLinearNs110} {T : ℝ} {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734]
    (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734) (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω))
    (hN : (N : ℝ) ≤ Real.exp T) (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T)
    (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T) (U : towerBound → ℤ) (hU : IsConvexMeasureEqPred184 U T₁) (P : Nat.Primes) :
    ∃ MatrixLinearNs2220 : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top A.toConvexMeasureNs210) ^ 2 ≤ 3 * T ∧
      A.primeDef_126 P (MatrixLinearNs2220.top A.toConvexMeasureNs210) ⊞₂ A.primeDef_126 P (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) = 0 ∧
      ∀ u : ℤ, A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 T₁) ⊞₂
        A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 fun ω => (mvpolyPolyDef_12 X (fun ω => u * U ω) ω, T₀ ω)) = A.primeDef_126 P (MatrixLinearNs2220.top A.toConvexMeasureNs210) := by
  classical
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_le_hyp_470 (ConvexMeasureNs72.convex_measure_eq_lem_6748 h_le_hyp_470.1)
  have val_fld_2864 : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have h2 := h1.trans hN
    by_contra h'
    have := Real.exp_lt_exp.2 (lt_of_not_ge h')
    rw [Real.exp_zero] at this
    linarith only [h2, this]
  refine ⟨MatrixLinearNs2220, ?_, ?_, ?_⟩
  · rw [WittSubspaceNs122.Is.top h_sum_hyp_130, convex_measure_eq_lem_5852 h_le_hyp_470.1]
    refine (log_card_sum_le_lem_20 h_le_hyp_470.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ZMod N × h_step_hyp_47426 × h_step_hyp_44734)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [val_fld_2864]
    · have hc : (Fintype.card (ZMod N × h_step_hyp_47426 × h_step_hyp_44734) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast
        have matrix_linear_eq_lem_9940 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [matrix_linear_eq_lem_9940]
        have h_deriv_hyp_28 : (0 : ℝ) ≤ (Fintype.card h_step_hyp_47426 : ℝ) := by positivity
        have h_eq_hyp_8490 : (0 : ℝ) ≤ (Fintype.card h_step_hyp_44734 : ℝ) := by positivity
        have val_fld_4070 : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_le_mul hN (mul_le_mul h_mem_hyp_3464 h_exp_card_le_hyp_4 h_eq_hyp_8490 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ZMod N × h_step_hyp_47426 × h_step_hyp_44734)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have htop : A.primeDef_126 P (MatrixLinearNs2220.top A.toConvexMeasureNs210) = MatrixLinearNs2220.top (A.res P) := by
      rw [WittSubspaceNs122.Is.top h_sum_hyp_130, WittSubspaceNs122.Is.top h_sum_hyp_130, convex_measure_eq_lem_3152 P h_le_hyp_470.1]
    have hneg : A.primeDef_126 P (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) = MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (A.res P) := by
      unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
      rw [convex_measure_eq_lem_3732]
      congr 1
      exact MatrixLinearNs110.witt_subspace_eq_of_prime_lem_82 A P (convex_measure_eq_lem_3806 _)
    rw [htop, hneg, CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 MatrixLinearNs2220
  · intro u
    have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (X ω, T₀ ω)) T₁) := by
      have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_470 (Equiv.prodAssoc (ZMod N) h_step_hyp_47426 h_step_hyp_44734).symm
      exact h
    obtain ⟨h_step_hyp_4904, val_fld_5822, hind⟩ := convex_measure_iff_lem_102.1 hE
    let f : h_step_hyp_44734 → ℤ := fun t => if h : ∃ ω, T₁ ω = t then U h.choose else 0
    have hf : ∀ ω, U ω = f (T₁ ω) := by
      intro ω
      have h : ∃ ω', T₁ ω' = T₁ ω := ⟨ω, rfl⟩
      simp only [f, h, dite_true]
      exact hU ω h.choose h.choose_spec.symm
    let e : h_step_hyp_44734 → (ZMod N × h_step_hyp_47426) ≃ (ZMod N × h_step_hyp_47426) := fun t =>
      (Equiv.addRight (((u * f t : ℤ)) : ZMod N)).prodCongr (Equiv.refl h_step_hyp_47426)
    obtain ⟨h_mem_hyp_1758, h_le_hyp_6506⟩ := Indep.wittSubspaceDef_454 h_step_hyp_4904 hind e
    have hY : (fun ω => (e (T₁ ω)) (X ω, T₀ ω)) = fun ω => (mvpolyPolyDef_12 X (fun ω => u * U ω) ω, T₀ ω) := by
      funext ω
      simp [e, mvpolyPolyDef_12, hf ω]
    rw [hY] at h_mem_hyp_1758 h_le_hyp_6506
    rw [convex_measure_eq_lem_3152 P val_fld_5822.1, convex_measure_eq_lem_3152 P h_mem_hyp_1758.1, WittSubspaceNs122.Is.top h_sum_hyp_130, convex_measure_eq_lem_3152 P h_le_hyp_470.1,
      ← (convex_measure_eq_zero_lem_1022 (W := A.res P) h_le_hyp_6506.symm).1]
    apply convex_measure_eq_lem_5488
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [mvpolyPolyDef_12, hf ω, hf ω', hX, h1]
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [mvpolyPolyDef_12, hf ω, hf ω', h1] at hX
      exact add_right_cancel hX

variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

theorem matrix_linear_prop_of_log_card_lem_8 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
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
    (h_step_hyp_53970 : ∀ a, IsConvexMeasureEqPred184 (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁)
    (P : Nat.Primes) (ul : ZMod P → ℤ) (hul : ∀ v, ((ul v : ℤ) : ZMod P) = v)
    (h_log_hyp_474 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T ^ 2) (h_ne_hyp_394 : ∀ v w', c w' ≠ ul v)
    (hv' : ∀ v, ω.ConvexMeasureNs2124 ε fun P' => ∀ w', (c w' : ZMod P') ≠ (ul v : ZMod P'))
    (h_eq_hyp_636 : ∀ v, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      core_arithmetic_iff_lem_206 X ω + ul v * V (some (.inr j)) ω) ≤ h_step_hyp_28944)
    {θ : ℝ} (hθ : 0 < θ) (h_le_hyp_10488 : θ ≤ 1) (h_eq_hyp_4880 : hi / lo ≤ ((P : ℕ) : ℝ) * (1 - θ))
    {q : ℕ} (hq : 2 * IsLogCardNeZeroPred MatrixLinearNs540 T ≤ q) (v : ZMod P) :
    CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤ (1 + 1 / θ) * (5 * (1 + hi / lo) * coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k) := by
  classical
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans (by norm_num) hk
  have core_arithmetic_exists_lem_758 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have prop_fld_1940 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith only [hT]
  have h_le_hyp_5542 : (0 : ℝ) ≤ MatrixLinearNs540 := by linarith only [prop_fld_806]
  have h_le_hyp_15048 : (0 : ℝ) ≤ lo := by linarith only [hlo]
  have h_lt_hyp_202 : (0 : ℝ) ≤ hi := by linarith only [hlo, hlh]
  have h_le_hyp_7030 : 0 ≤ e₁ := by
    have prop_fld_734 : ε < 1 := by
      by_contra h'
      have h := not_lt.mp h'
      have core_arithmetic_eq_lem_1694 : (0 : ℝ) ≤ k + 2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h core_arithmetic_eq_lem_1694, hε, core_arithmetic_exists_lem_758]
    obtain ⟨P', hP', hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (val_fld_5684 ⟨0, lt_of_lt_of_le (by norm_num) hk⟩) prop_fld_734
    obtain ⟨E, hE⟩ := prop_fld_166 P' hP'
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨h_abs_lt_hyp_38, h_step_hyp_11764, h_mem_hyp_3560, h_le_hyp_6706, hneg⟩ := core_arithmetic_prop_of_log_card_lem_30 w j b V c D hT hn hcard hb prop_fld_806 val_fld_3706 he₁ prop_fld_186 hsupp prop_fld_2134
    hint hk val_fld_2332 (by linarith only [hlo]) hlh hhi hV prop_fld_166 hτ prop_fld_1744 card_fld hc diff_on_diff_exists_lem_8 prop_fld_2334 hg hR hfin hD val_fld_5684 hε hΛ
  obtain ⟨y, -, h_step_hyp_7018, h_step_hyp_37684, h_step_hyp_18182, h_step_hyp_26628⟩ := matrix_linear_prop_of_log_card_lem_4 w j b V c D hT hn hcard hb prop_fld_806 val_fld_3706 he₁ prop_fld_186 hsupp prop_fld_2134
    hint hk val_fld_2332 hlo hlh hhi hV prop_fld_166 hτ prop_fld_1744 card_fld hc diff_on_diff_exists_lem_8 prop_fld_2334 hg hR hfin hD val_fld_5684 hε hΛ X T₀ T₁ h_le_hyp_470 hN h_mem_hyp_3464 h_exp_card_le_hyp_4
    h_le_hyp_10942 h_step_hyp_53970 hV₁
  have matrix_linear_exists_lem_288 := fun v : ZMod P => matrix_linear_prop_of_log_card_lem_2 w j b V c D hT hn hcard hb prop_fld_806 val_fld_3706 he₁ prop_fld_186 hsupp prop_fld_2134
    hint hk val_fld_2332 hlo hlh hhi hV prop_fld_166 hτ prop_fld_1744 card_fld hc diff_on_diff_exists_lem_8 prop_fld_2334 hg hR hfin hD val_fld_5684 hε hΛ X T₀ T₁ h_le_hyp_470 hN h_mem_hyp_3464 h_exp_card_le_hyp_4
    h_le_hyp_10942 h_step_hyp_53970 hV₁ (ul v) (h_log_hyp_474 v) (hv' v) (h_eq_hyp_636 v)
  choose x _ h_step_hyp_19872 hxd hxn h_step_hyp_39870 using matrix_linear_exists_lem_288
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130, h_le_hyp_9770, core_arithmetic_eq_lem_21894⟩ := matrix_linear_le_of_exp_prime_lem (A := w.A) X T₀ T₁ h_le_hyp_470 hN h_mem_hyp_3464 h_exp_card_le_hyp_4 (V (some (.inr j))) (hV₁ j) P
  have h_le_hyp_5548 : 0 ≤ coreArithmeticDef_1238 MatrixLinearNs540 T h_step_hyp_28944 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold coreArithmeticDef_1238 coreArithmeticDef_620
    positivity
  have h_sum_hyp_8 : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T + 10 * MatrixLinearNs540 ^ 2 * T + 1 ≤
      coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold coreArithmeticDef_1628
    linarith only [h_le_hyp_5548]
  have h_le_hyp_5322 : (1 : ℝ) ≤ MatrixLinearNs540 * T := by nlinarith only [prop_fld_806, hT]
  have h_le_hyp_916 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [core_arithmetic_exists_lem_758]
  have h_det_ne_zero_hyp_24 : (matrixDef_26 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [matrixDef_26, Matrix.det_fin_two_of]
  have h_step_hyp_54424 : ∀ v, D.g v 0 0 * matrixDef_26 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g v 0 1 * matrixDef_26 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro v
    rw [hg v]
    simp [matrixDef_26, convexMeasureDef_306]
  have h_step_hyp_42908 : ∀ v : ZMod P, (convexMeasureDef_306 (ul v)).det ≠ 0 := by
    intro v
    simp [convexMeasureDef_306, Matrix.det_fin_two_of]
  have h_step_hyp_26542 : ∀ (v : ZMod P) w', D.g w' 0 0 * convexMeasureDef_306 (ul v) 0 1 ≠ D.g w' 0 1 * convexMeasureDef_306 (ul v) 0 0 := by
    intro v w'
    rw [hg w']
    have h1 : ((c w' : ℤ) : ℚ) ≠ ((ul v : ℤ) : ℚ) := by exact_mod_cast h_ne_hyp_394 v w'
    simp only [convexMeasureDef_306, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, mul_one]
    intro h
    exact h1 (by linarith only [h])
  let h_step_hyp_7600 := matrixDetDef_34 D (matrixDef_26 OnePoint.infty) h_det_ne_zero_hyp_24 h_step_hyp_54424 y (IsLogCardNeZeroPred MatrixLinearNs540 T) h_step_hyp_7018
  let CoreArithmeticNs1746 : ZMod P → ConvexMeasureNs2026.Data2 w.A.M (k + 1) := fun v =>
    matrixDetDef_34 D (convexMeasureDef_306 (ul v)) (h_step_hyp_42908 v) (h_step_hyp_26542 v) (x v) (IsLogCardNeZeroPred MatrixLinearNs540 T) (h_step_hyp_19872 v)
  have hgi : ∀ w' : Fin k, h_step_hyp_7600.g w'.castSucc = D.g w' := fun w' => by simp [h_step_hyp_7600, matrixDetDef_34]
  have hzi : ∀ w' : Fin k, h_step_hyp_7600.z w'.castSucc = D.z w' := fun w' => by simp [h_step_hyp_7600, matrixDetDef_34]
  have h_integrable_hyp_56 : ∀ w' : Fin k, h_step_hyp_7600.R w'.castSucc = D.R w' := fun w' => by simp [h_step_hyp_7600, matrixDetDef_34]
  have h_step_hyp_15664 : ∀ v (w' : Fin k), (CoreArithmeticNs1746 v).g w'.castSucc = D.g w' := fun v w' => by simp [CoreArithmeticNs1746, matrixDetDef_34]
  have witt_subspace_prop_lem_538 : ∀ v (w' : Fin k), (CoreArithmeticNs1746 v).z w'.castSucc = D.z w' := fun v w' => by simp [CoreArithmeticNs1746, matrixDetDef_34]
  have h_supp_mem_hyp_58 : ∀ v (w' : Fin k), (CoreArithmeticNs1746 v).R w'.castSucc = D.R w' := fun v w' => by simp [CoreArithmeticNs1746, matrixDetDef_34]
  have h_step_hyp_22532 : h_step_hyp_7600.g (Fin.last k) = matrixDef_26 OnePoint.infty := by simp [h_step_hyp_7600, matrixDetDef_34]
  have h_step_hyp_7002 : h_step_hyp_7600.z (Fin.last k) = y := by simp [h_step_hyp_7600, matrixDetDef_34]
  have h_mem_hyp_2112 : h_step_hyp_7600.R (Fin.last k) = IsLogCardNeZeroPred MatrixLinearNs540 T := by simp [h_step_hyp_7600, matrixDetDef_34]
  have hgl : ∀ v, (CoreArithmeticNs1746 v).g (Fin.last k) = convexMeasureDef_306 (ul v) := fun v => by simp [CoreArithmeticNs1746, matrixDetDef_34]
  have h_log_height_finrank_le_hyp : ∀ v, (CoreArithmeticNs1746 v).z (Fin.last k) = x v := fun v => by simp [CoreArithmeticNs1746, matrixDetDef_34]
  have h_step_hyp_27298 : ∀ v, (CoreArithmeticNs1746 v).R (Fin.last k) = IsLogCardNeZeroPred MatrixLinearNs540 T := fun v => by simp [CoreArithmeticNs1746, matrixDetDef_34]
  have h_eq_hyp_7882 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_lt_hyp_202
  have h_eq_hyp_7984 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048
  have h_step_hyp_56588 : (0 : ℝ≥0) < lo.toNNReal := Real.toNNReal_pos.mpr (by linarith only [hlo])
  have h_step_hyp_30462 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have h_mem_hyp_3296 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ ((P : ℕ) : ℝ) * (1 - θ) := by
    rw [h_eq_hyp_7882, h_eq_hyp_7984]; exact h_eq_hyp_4880
  have hsq := Real.sq_sqrt h_abs_lt_hyp_38
  have hs0 := Real.sqrt_nonneg (sumDef_546 n b)
  have h_le_hyp_6168 : 0 ≤ (k : ℝ) ^ 2 * MatrixLinearNs540 * T := by positivity
  have hz2 : ∀ w', norm_integral_eq_of_measurable_lem (D.z w') ^ 2 ≤ sumDef_546 n b + 3 * MatrixLinearNs540 * T * e₁ := by
    intro w'
    have h2 : norm_integral_eq_of_measurable_lem (D.z w') ^ 2 ≤ (√(sumDef_546 n b) + e₁) ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (h_mem_hyp_3560 w') 2
    have h3 := mul_le_mul_of_nonneg_right h_step_hyp_11764 h_le_hyp_7030
    have h4 := mul_le_mul_of_nonneg_right he₁ h_le_hyp_7030
    have h5 : MatrixLinearNs540 * e₁ * 1 ≤ MatrixLinearNs540 * e₁ * T :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (mul_nonneg h_le_hyp_5542 h_le_hyp_7030)
    nlinarith only [h2, hsq, h3, h4, h5]
  have h_eq_hyp_7932 : ∀ w', (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (D.z w') ^ 2 ≤ (k : ℝ) ^ 2 * sumDef_546 n b +
      coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    intro w'
    have h1 := mul_le_mul_of_nonneg_left (hz2 w') (sq_nonneg (k : ℝ))
    have h2 : 3 * (k : ℝ) ^ 2 * MatrixLinearNs540 * T * e₁ ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by
      nlinarith only [h_le_hyp_6168, h_le_hyp_7030]
    nlinarith only [h1, h2, h_sum_hyp_8, h_le_hyp_5542, val_fld_2864]
  have h_step_hyp_51018 : 0 ≤ coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_le_hyp_7030]
      positivity
    nlinarith only [this, h_sum_hyp_8, h_le_hyp_5542, val_fld_2864]
  have h_step_hyp_26934 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ k * (MatrixLinearNs540 * T + e₁) := by
    refine (sum_le_lem_238 D (by simp)).trans ?_
    calc ∑ w', norm_integral_eq_of_measurable_lem (D.z w') ≤ ∑ h_step_hyp_37532 : Fin k, (MatrixLinearNs540 * T + e₁) :=
          Finset.sum_le_sum fun w' _ => (h_mem_hyp_3560 w').trans (by linarith only [h_step_hyp_11764])
      _ = k * (MatrixLinearNs540 * T + e₁) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 3 * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h1 : 3 * ((k : ℝ) * (MatrixLinearNs540 * T)) ≤ 300 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right h_le_hyp_916 (by positivity : (0 : ℝ) ≤ MatrixLinearNs540 * T), h_le_hyp_6168]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right h_le_hyp_916 h_le_hyp_7030
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (MatrixLinearNs540 * T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_le_hyp_5322]
      nlinarith only [h3, h4, h_le_hyp_7030, h_le_hyp_6168]
    have core_arithmetic_eq_lem_23628 : 100 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * T) * e₁ + 300 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by ring
    nlinarith only [h_step_hyp_26934, h1, h2, core_arithmetic_eq_lem_23628, h_sum_hyp_8, h_le_hyp_5542, val_fld_2864]
  have h_step_hyp_32114 := h_le_hyp_6706
  have h_step_hyp_57044 := h_step_hyp_26628 h_step_hyp_7600 hgi hzi h_integrable_hyp_56 h_step_hyp_22532 h_step_hyp_7002 h_mem_hyp_2112
  rw [← h_eq_hyp_7882] at h_step_hyp_57044
  have h_eq_hyp_9068 : ∀ v, 2 * k * (lo.toNNReal : ℝ) * (IsPrimeSumIntegralNeZeroPred n (b none) +
      sumDef_352 n (fun a : σ₀ => b (some (.inl a)))) - coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      norm_integral_eq_of_measurable_lem ((CoreArithmeticNs1746 v).matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
    intro v
    rw [h_eq_hyp_7984]
    exact h_step_hyp_39870 v (CoreArithmeticNs1746 v) (h_step_hyp_15664 v) (witt_subspace_prop_lem_538 v) (h_supp_mem_hyp_58 v) (hgl v) (h_log_height_finrank_le_hyp v) (h_step_hyp_27298 v)
  have h_ne_zero_hyp_1932 : -(k * (hi.toNNReal : ℝ) * (sumDef_352 n (fun b' : σ₁ => b (some (.inr b'))) +
      (IsPrimeSumIntegralNeZeroPred n (b none) + sumDef_352 n (fun a : σ₀ => b (some (.inl a)))))) -
      coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      (hi.toNNReal : ℝ) * ∑ w', tensorLiouvilleDef_126 (D.z w') (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    rw [h_eq_hyp_7882]
    set M := sumDef_352 n (fun b' : σ₁ => b (some (.inr b'))) +
      (IsPrimeSumIntegralNeZeroPred n (b none) + sumDef_352 n (fun a : σ₀ => b (some (.inl a))))
    have hsum : (k : ℝ) * (-M - 10 * (e₁ + 3) * T) ≤ ∑ w', tensorLiouvilleDef_126 (D.z w') (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
      calc (k : ℝ) * (-M - 10 * (e₁ + 3) * T) = ∑ h_step_hyp_37532 : Fin k, (-M - 10 * (e₁ + 3) * T) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun w' _ => hneg MatrixLinearNs2220 h_sum_hyp_130 w'
    have h1 := mul_le_mul_of_nonneg_left hsum h_lt_hyp_202
    have h2 : hi * ((k : ℝ) * (10 * (e₁ + 3) * T)) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by
      have h_eq_hyp_1590 : 0 ≤ (e₁ + 3) * T := by
        have : 0 ≤ e₁ + 3 := by linarith only [h_le_hyp_7030]
        positivity
      have h3 : hi * (k : ℝ) ≤ MatrixLinearNs540 * (k : ℝ) ^ 2 :=
        mul_le_mul hhi h_le_hyp_916 (by positivity) h_le_hyp_5542
      have hpos : 0 ≤ MatrixLinearNs540 * (k : ℝ) ^ 2 * ((e₁ + 3) * T) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h3 h_eq_hyp_1590, hpos]
    nlinarith only [h1, h2, h_sum_hyp_8, h_le_hyp_5542, val_fld_2864]
  have key := core_arithmetic_prop_of_zmod_lem_64 (A := w.A) P schemes_curves_mem_lem_272 D h_step_hyp_7600 CoreArithmeticNs1746 hgi hzi h_integrable_hyp_56 h_step_hyp_15664 witt_subspace_prop_lem_538 h_supp_mem_hyp_58 h_step_hyp_56588 h_step_hyp_30462 hθ h_le_hyp_10488 h_mem_hyp_3296
    (fun v => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (mvpolyPolyDef_12 X (fun ω => ul v * V (some (.inr j)) ω) ω, T₀ ω))
    ul hul h_le_hyp_9770 (fun v => core_arithmetic_eq_lem_21894 (ul v)) hq x h_step_hyp_7018 h_step_hyp_19872 h_step_hyp_22532 h_step_hyp_7002 h_mem_hyp_2112 hgl h_log_height_finrank_le_hyp h_step_hyp_27298 h_step_hyp_37684 hxd h_step_hyp_51018 h_eq_hyp_7932 h_step_hyp_32114 h_step_hyp_57044
    h_eq_hyp_9068 h_ne_zero_hyp_1932 h_step_hyp_18182 hxn hδ v
  rw [h_eq_hyp_7882, h_eq_hyp_7984] at key
  exact key

end AnalyticZeroFree
