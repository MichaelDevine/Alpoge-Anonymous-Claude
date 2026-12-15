module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
namespace CombinatoricsGraphNs870
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 CombinatoricsGraphNs730

variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

def IsExpCardZmodLePred (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) (v' : ℤ) : Fin (k + 1) → OnePoint (PrimeZmodPrimeStruct P) :=
  fun v => Fin.lastCases ((v' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) (primePrimeDef_10 P c) v

theorem combinatorics_graph_le_of_exp_card_lem {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] {T : ℝ} (hT : 0 ≤ T)
    (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734) (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω))
    (U : towerBound → ℤ) (hU : Loc U) (hN : (N : ℝ) ≤ Real.exp T) (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T) :
    Loc (fun ω => (mvpolyPolyDef_12 X U ω, T₀ ω)) ∧ PlacedTensorLiouville.MatrixLinearNs370.H (fun ω => (mvpolyPolyDef_12 X U ω, T₀ ω)) ≤ 2 * T := by
  have hL : Loc (fun ω => (mvpolyPolyDef_12 X U ω, T₀ ω)) := by
    refine Loc.convex_measure_eq_lem_7476 (h_le_hyp_470.1.mvpoly_poly_eq_lem_28 hU) fun ω ω' h => ?_
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := h
    simp only [mvpolyPolyDef_12, h1, h2, h3]
  refine ⟨hL, (log_card_sum_le_lem_20 hL).trans ?_⟩
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rcases eq_or_ne (Fintype.card h_step_hyp_47426 : ℝ) 0 with h0 | h0
  · rw [h0, mul_zero, Real.log_zero]; linarith
  · have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hc0 : (0 : ℝ) < Fintype.card h_step_hyp_47426 := lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm
    rw [Real.log_mul val_fld_4070.ne' hc0.ne']
    have h1 := (Real.log_le_log val_fld_4070 hN).trans (by rw [Real.log_exp])
    have h2 := (Real.log_le_log hc0   h_mem_hyp_3464).trans (by rw [Real.log_exp])
    linarith

open Classical in
theorem combinatorics_graph_prop_of_log_prime_lem_12 (P : Nat.Primes) (h_step_hyp_36616 : P ∈ ω.S) (v' : ℤ) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    (prop_fld_806 : 100 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (he₁ : e₁ ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120)
    (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) (hV : ∀ α, Loc (V α))
    (prop_fld_166 : ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (hτ : 0 ≤ τ) (prop_fld_1744 : τ ≤ h_step_hyp_28944) (card_fld : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_hyp_28944 ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (hv' : ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (val_fld_5684 : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734)
    (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T) (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T) (h_le_hyp_10942 : V none = core_arithmetic_iff_lem_206 X)
    (h_step_hyp_53970 : ∀ a, IsConvexMeasureEqPred184 (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁)
    (h_eq_hyp_636 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ core_arithmetic_iff_lem_206 X ω + v' * V (some (.inr j)) ω) ≤ h_step_hyp_28944)
    (y : w.A.M.F) (hy : dist (w.A.primeDef_126 P y) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P)
      (fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3)
    (h_step_hyp_7600 : ConvexMeasureNs2026.Data2 w.A.M (k + 1)) (h2 : ∀ v : Fin k, h_step_hyp_7600.z v.castSucc = D.z v) (h5 : h_step_hyp_7600.z (Fin.last k) = y)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (IsExpCardZmodLePred P c v' v) = w.A.primeDef_126 P (h_step_hyp_7600.z v)) →
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) z OnePoint.infty) ^ 2 ≤ norm_integral_eq_of_measurable_lem (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 + 1)
    (mvpoly_poly_ideal_exists_lem_42 : ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (primePrimeDef_10 P c v) = w.A.primeDef_126 P (D.z v)) →
      norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) z OnePoint.infty) ^ 2) :
    2 * k * lo * (IsPrimeSumIntegralNeZeroPred n (b none) + sumDef_352 n (fun a : σ₀ => b (some (.inl a)))) -
        coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      norm_integral_eq_of_measurable_lem (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P h_step_hyp_36616
  obtain ⟨E, hE⟩ := prop_fld_166
  have h_step_hyp_36184 : CombinatoricsGraphNs150 h_step_hyp_28944 E V := ⟨hE.1, fun α => (hE.2 α).trans prop_fld_1744⟩
  set S := w.sys P h7 with hS
  set x := zmodDef_344 S n b E none (some (.inr j)) with hx
  set CombinatoricsGraphNs1088 : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with h_tot_deg_le_hyp_6
  set coreArithmeticDef_2466 : OnePoint (ZMod P) := ((v' : ZMod P) : OnePoint (ZMod P)) with mvpolyPolyMatrixDef_154
  have h_inj_hyp_128 : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : CombinatoricsGraphNs1088.card = k := by
    rw [h_tot_deg_le_hyp_6, Finset.card_image_of_injective _ h_inj_hyp_128]; simp
  have h_step_hyp_51838 : (OnePoint.infty : OnePoint (ZMod P)) ∉ CombinatoricsGraphNs1088 := by simp [h_tot_deg_le_hyp_6]
  have h_exp_le_hyp_16 : ∀ v, ((c v : ZMod P) : OnePoint (ZMod P)) ≠ coreArithmeticDef_2466 := fun v h => hv' v (OnePoint.coe_injective h)
  have h_card_hyp_180 : coreArithmeticDef_2466 ∉ CombinatoricsGraphNs1088 := by
    rw [h_tot_deg_le_hyp_6, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact h_exp_le_hyp_16 v h
  have hk' : 3 ≤ CombinatoricsGraphNs1088.card := hNcard ▸ hk
  have h_supp_exists_hyp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (prop_fld_2134 P h_step_hyp_36616)⟩
  have h_log_hyp_132 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / CombinatoricsGraphNs1088.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact val_fld_2332
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have IsFinrankHasSumSumExistsPred := core_arithmetic_prop_of_log_card_lem_4 S j b CombinatoricsGraphNs1088 w.matrix_linear_mem_lem_64 val_fld_5822 hn hcard hb val_fld_3706 h_supp_exists_hyp hint h_step_hyp_51838 hk' h_log_hyp_132 (by linarith) hlh hhi
    E hE.1
  have wp := matrix_linear_prop_of_log_card_lem_12 S j b CombinatoricsGraphNs1088 w.matrix_linear_mem_lem_64 val_fld_5822 hn hcard hb val_fld_3706 h_supp_exists_hyp hint h_step_hyp_51838 hk' h_log_hyp_132 (by linarith) hlh hhi
    (le_trans hτ prop_fld_1744) card_fld X T₀ T₁ h_le_hyp_470 hN h_mem_hyp_3464 h_exp_card_le_hyp_4 V h_le_hyp_10942 (fun a => ⟨hV _, h_step_hyp_53970 a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E h_step_hyp_36184
    v' h_card_hyp_180 h_eq_hyp_636
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    IsFinrankHasSumSumExistsPred.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_step_hyp_3670 : ∀ v, (w.core P).convexMeasureDef_4 (x (c v)) =
      w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.convex_measure_eq_of_zmod_lem_160 P h7]; rfl
  have hx0 : ∀ s, norm_integral_eq_of_measurable_lem (x s) ≤ MatrixLinearNs540 * T := by
    intro s
    have h1 := IsFinrankHasSumSumExistsPred.2.1 s
    have h2 := IsFinrankHasSumSumExistsPred.2.1 0
    have h_ne_zero_hyp_2016 : x 0 = Cone.ideal_mem_of_mvpoly_poly_lem S n b fun o α => E α o := by
      simp [hx, zmodDef_344, zmodZmodDef_24]
    have h3 : norm_integral_eq_of_measurable_lem (x 0) ≤ MatrixLinearNs540.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [h_ne_zero_hyp_2016]
      refine Cone.log_card_le_lem_150 S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (val_fld_3706 α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : norm_integral_eq_of_measurable_lem (x s) = norm_integral_eq_of_measurable_lem (x 0) := by
      have := convex_measure_eq_zero_lem_728 (x s); have := convex_measure_eq_zero_lem_728 (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have h_step_hyp_40068 : PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem]
  have h_step_hyp_33464 : ∀ v, primePrimeDef_10 P c v = PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (combinatorics_graph_prop_of_prime_lem P (c v)).symm
  have h_inj_hyp_316 : Function.Injective (primePrimeDef_10 P c) := fun a a' h => by
    rw [h_step_hyp_33464, h_step_hyp_33464] at h
    exact h_inj_hyp_128 ((PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective h)
  have h_mem_hyp_2724 : ∀ v, Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P)) (primePrimeDef_10 P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_step_hyp_33464]; exact Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective _
  have h_step_hyp_56842 : PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P) coreArithmeticDef_2466 = ((v' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := combinatorics_graph_prop_of_prime_lem P v'
  have h_mem_hyp_2980 : Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P)) ((v' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = coreArithmeticDef_2466 := by
    rw [← h_step_hyp_56842]; exact Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective _
  have h_step_hyp_2332 : CombinatoricsGraphNs1088.map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) = Finset.univ.image (primePrimeDef_10 P c) := by
    rw [h_tot_deg_le_hyp_6, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_step_hyp_33464 v).symm
  have h_eq_hyp_670 : (insert coreArithmeticDef_2466 CombinatoricsGraphNs1088).map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) = Finset.univ.image (IsExpCardZmodLePred P c v') := by
    rw [Finset.map_insert, h_step_hyp_2332]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', IsExpCardZmodLePred,
      Fin.lastCases_castSucc, Fin.lastCases_last, h_step_hyp_56842]
    tauto
  set z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := Function.extend (primePrimeDef_10 P c) (fun v => w.A.primeDef_126 P (D.z v)) 0
    with h_step_hyp_5108
  have hz : ∀ v, z (primePrimeDef_10 P c v) = w.A.primeDef_126 P (D.z v) := fun v => h_inj_hyp_316.extend_apply _ _ v
  set h_step_hyp_10892 := Function.update z ((v' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) (w.A.primeDef_126 P y) with h_step_hyp_52002
  have h_ne_hyp_36 : ∀ v, primePrimeDef_10 P c v ≠ ((v' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := fun v h => by
    rw [h_step_hyp_33464, ← h_step_hyp_56842] at h
    exact h_exp_le_hyp_16 v ((PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective h)
  have hzV : ∀ v, h_step_hyp_10892 (IsExpCardZmodLePred P c v' v) = w.A.primeDef_126 P (h_step_hyp_7600.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_step_hyp_52002, IsExpCardZmodLePred, h5]
    | cast u => simp [h_step_hyp_52002, IsExpCardZmodLePred, Function.update_of_ne (h_ne_hyp_36 u), hz, h2]
  set Y : towerBound → ZMod N × h_step_hyp_47426 := fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with h_step_hyp_54166
  obtain ⟨h_step_hyp_18210, h_step_hyp_7008⟩ := combinatorics_graph_le_of_exp_card_lem (by linarith) X T₀ T₁ h_le_hyp_470 (fun ω => v' * V (some (.inr j)) ω)
    ((hV _).comp fun t => v' * t) hN h_mem_hyp_3464
  set F₁ := lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Y with h_step_hyp_36682
  set IsProdLePred14 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun s =>
    (w.core P).convexMeasureDef_4 (IsPrimeExistsPred20 x (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s)) with hfw
  set h_step_hyp_41550 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun s =>
    (w.core P).convexMeasureDef_4 (Function.update (IsPrimeExistsPred20 x) coreArithmeticDef_2466 F₁ (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s))
    with h_step_hyp_63294
  have h_step_hyp_24536 : ∀ v, IsProdLePred14 (primePrimeDef_10 P c v) = w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_mem_hyp_2724]
    rw [← h_step_hyp_3670, ← hcong]
    rfl
  have h_step_hyp_5634 : ∀ v, h_step_hyp_41550 (IsExpCardZmodLePred P c v' v.castSucc) = IsProdLePred14 (primePrimeDef_10 P c v) := by
    intro v
    simp only [h_step_hyp_63294, hfw, IsExpCardZmodLePred, Fin.lastCases_castSucc, h_mem_hyp_2724]
    rw [Function.update_of_ne (h_exp_le_hyp_16 v)]
  have h_inj_hyp_340 : Function.Injective (IsExpCardZmodLePred P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [IsExpCardZmodLePred, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_ne_hyp_36 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [IsExpCardZmodLePred, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_ne_hyp_36 u)
      | cast u' => simp only [IsExpCardZmodLePred, Fin.lastCases_castSucc] at h; rw [h_inj_hyp_316 h]
  have h_step_hyp_38314 : dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) z OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) IsProdLePred14 OnePoint.infty) ≤ k * e₁ := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_hyp_316 h]
    calc ∑ v, dist (z (primePrimeDef_10 P c v)) (IsProdLePred14 (primePrimeDef_10 P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_step_hyp_24536]; exact val_fld_5684 v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).convexMeasureDef_4 F₁ = lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Y := by
    rw [h_step_hyp_36682, Core.convex_measure_eq_zero_lem_566, Core.convex_measure_iff_lem_276 _ h_step_hyp_18210]
  have h_sum_le_hyp_20 : dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) h_step_hyp_10892 OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) h_step_hyp_41550 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_hyp_340 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (h_step_hyp_10892 (IsExpCardZmodLePred P c v' v.castSucc)) (h_step_hyp_41550 (IsExpCardZmodLePred P c v' v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzV, h_step_hyp_5634, h2, h_step_hyp_24536]; exact val_fld_5684 v E hE
        _ = k * e₁ := by simp
    · rw [hzV, h5]
      simp only [h_step_hyp_63294, IsExpCardZmodLePred, Fin.lastCases_last, h_mem_hyp_2980, Function.update_self]
      rw [hF₁]; exact hy
  have h_step_hyp_30098 : ∀ u, norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 x u) ≤ MatrixLinearNs540 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [IsPrimeExistsPred20, OnePoint.elim_infty]; rw [norm_integral_eq_of_measurable_lem, dist_self]; positivity
    | coe a => exact hx0 _
  have h_sum_hyp_338 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have h_le_hyp_12868 : norm_integral_eq_of_measurable_lem F₁ ≤ lo * T := by
    rw [h_step_hyp_36682, convex_measure_eq_lem_6884, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Y) = √(norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Y) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
      _ = √(PlacedTensorLiouville.MatrixLinearNs370.H Y) := by rw [convex_measure_eq_lem_5852 h_step_hyp_18210]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_step_hyp_7008
      _ ≤ T := h_sum_hyp_338
  have h_le_hyp_10428 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) CombinatoricsGraphNs1088 (IsPrimeExistsPred20 x) OnePoint.infty) ≤ k * (MatrixLinearNs540 * T) := by
    refine (sum_le_of_prime_zmod_lem_8 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_step_hyp_30098 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_le_hyp_10160 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert coreArithmeticDef_2466 CombinatoricsGraphNs1088) (Function.update (IsPrimeExistsPred20 x) coreArithmeticDef_2466 F₁)
      OnePoint.infty) ≤ k * (MatrixLinearNs540 * T) + lo * T := by
    refine (sum_le_of_prime_zmod_lem_8 _ _ _).trans ?_
    rw [Finset.sum_insert h_card_hyp_180, Function.update_self, add_comm]
    refine add_le_add ?_ h_le_hyp_12868
    refine (Finset.sum_le_card_nsmul CombinatoricsGraphNs1088 _ (MatrixLinearNs540 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_card_hyp_180 hu)]; exact h_step_hyp_30098 u
    · rw [hNcard, nsmul_eq_mul]
  have h_step_hyp_62222 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) CombinatoricsGraphNs1088 (IsPrimeExistsPred20 x) OnePoint.infty) =
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) IsProdLePred14 OnePoint.infty) := by
    rw [combinatorics_graph_eq_of_prime_zmod_lem_12, h_step_hyp_2332, h_step_hyp_40068]
  have h_step_hyp_32320 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert coreArithmeticDef_2466 CombinatoricsGraphNs1088) (Function.update (IsPrimeExistsPred20 x) coreArithmeticDef_2466 F₁)
      OnePoint.infty) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) h_step_hyp_41550 OnePoint.infty) := by
    rw [combinatorics_graph_eq_of_prime_zmod_lem_12, h_eq_hyp_670, h_step_hyp_40068]
  have h_eq_hyp_4936 := (convex_measure_eq_of_prime_lem_50 w.matrix_linear_mem_lem_64 (σ := σ₀) (fun a => b (some (.inl a))) (fun _ => hb _)
    (fun _ => h_supp_exists_hyp _)).2
  have h_step_hyp_55410 : Cone.mass_2 (P : ℕ) n (b none) = IsPrimeSumIntegralNeZeroPred n (b none) := by
    have := (convex_measure_eq_of_prime_lem_50 w.matrix_linear_mem_lem_64 (σ := Unit) (fun _ => b none) (fun _ => hb _) (fun _ => h_supp_exists_hyp _)).2
    simpa [sumPrimeDef_6, sumDef_352] using this
  have matrix_linear_exists_lem_38 := wp OnePoint.infty
  rw [h_step_hyp_55410, h_eq_hyp_4936, hNcard, h_step_hyp_62222, h_step_hyp_32320] at matrix_linear_exists_lem_38
  rw [h_step_hyp_62222] at h_le_hyp_10428
  rw [h_step_hyp_32320] at h_le_hyp_10160
  have h_eq_hyp_1888 := polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_10892 hzV
  have h_step_hyp_42380 := mvpoly_poly_ideal_exists_lem_42 z hz
  set A := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) h_step_hyp_10892 OnePoint.infty) with hA
  set A' := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) h_step_hyp_41550 OnePoint.infty) with hA'
  set B₀ := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) z OnePoint.infty) with hB₀
  set B' := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) IsProdLePred14 OnePoint.infty) with hB'
  have h_step_hyp_46682 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) h_step_hyp_41550 OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (IsExpCardZmodLePred P c v')) h_step_hyp_10892 OnePoint.infty) 0
    rw [dist_comm] at h_sum_le_hyp_20
    simp only [hA, hA', norm_integral_eq_of_measurable_lem] at this ⊢
    linarith
  have h_nat_deg_eq_hyp_30 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) z OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P c)) IsProdLePred14 OnePoint.infty) 0
    simp only [hB₀, hB', norm_integral_eq_of_measurable_lem] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ MatrixLinearNs540 * T := by positivity
  have h_mem_hyp_444 : (k : ℝ) * (MatrixLinearNs540 * T) + lo * T ≤ 2 * k * (MatrixLinearNs540 * T) := by
    have : lo * T ≤ MatrixLinearNs540 * T := mul_le_mul_of_nonneg_right (hlh.trans hhi) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_eq_hyp_4092 := combinatorics_graph_le_lem_708 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) (by positivity) h_step_hyp_46682 h_le_hyp_10160
  have h_eq_hyp_4010 := combinatorics_graph_le_lem_3198 (convex_measure_eq_zero_lem_728 _) h_nat_deg_eq_hyp_30 h_le_hyp_10428 (by positivity)
  have h1 : 2 * ((k : ℝ) * (MatrixLinearNs540 * T) + lo * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
    have := mul_le_mul h_mem_hyp_444 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
    have h_le_hyp_9770 : MatrixLinearNs540 ≤ MatrixLinearNs540 * T := by nlinarith only [hT, prop_fld_806]
    have : e₁ * e₁ ≤ (e₁ + 3) * (MatrixLinearNs540 * T) := mul_le_mul (by linarith) (he₁.trans h_le_hyp_9770) he₀ (by linarith)
    have core_arithmetic_eq_lem_1694 : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this core_arithmetic_eq_lem_1694]
  have h3 : 2 * ((k : ℝ) * (MatrixLinearNs540 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (MatrixLinearNs540 * T) ≤ k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (MatrixLinearNs540 * T))
      linarith only [this]
    linarith only [this]
  have h_le_hyp_11322 : 0 ≤ 10 * MatrixLinearNs540 ^ 2 * T := by positivity
  have h_eq_hyp_3808 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by positivity
  unfold coreArithmeticDef_1628
  have h_eq_hyp_1620 : 2 * (k : ℝ) * lo * (IsPrimeSumIntegralNeZeroPred n (b none) + sumDef_352 n (fun a : σ₀ => b (some (.inl a)))) =
      2 * k * lo * IsPrimeSumIntegralNeZeroPred n (b none) + 2 * k * lo * sumDef_352 n (fun a : σ₀ => b (some (.inl a))) := by ring
  linarith only [h_eq_hyp_1888, h_step_hyp_42380, h_eq_hyp_4092, h_eq_hyp_4010, matrix_linear_exists_lem_38, h1, h2', h3, h_le_hyp_11322, h_eq_hyp_3808, h_eq_hyp_1620]

end CombinatoricsGraphNs870
end AnalyticZeroFree
