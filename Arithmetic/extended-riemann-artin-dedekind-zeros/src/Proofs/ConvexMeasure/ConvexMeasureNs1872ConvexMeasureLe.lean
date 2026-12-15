module

public import Proofs.ConvexMeasure.ConvexMeasureNs1044AuxIntegrableEqMeasurable
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1044CombinatoricsGraphPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1506ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs134LogCardSum
public import Proofs.ConvexMeasure.ConvexMeasureNs1044ConvexMeasureLog
public import Proofs.CoreArithmetic.AnalyticZeroFreeMatrixMatrix212
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440 AnalyticZeroFree.CombinatoricsGraphNs730

set_option maxHeartbeats 800000 in
open Classical in
theorem convex_measure_le_lem_2728 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ (D : ConvexMeasureNs2026.Data2 w.A.M k) (δ : ℝ), 0 ≤ δ →
      (∀ u, dist (D.z u) (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ δ) →
      sc.ω.ConvexMeasureNs2124 ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun v => (ν v : ZMod P)) ∧ (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
        ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (primePrimeDef_10 P ν v) = w.A.primeDef_126 P (D.z v)) →
          k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st - 2 * Fintype.card Pl -
              (k * (δ + σ' * (sc.T ^ c₁)⁻¹) * √(sumDef_196 sc.n st + Fintype.card σ) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                  (sc.T ^ c₁)⁻¹)))) ≤
            tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P ν)) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
              (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) := by
  obtain ⟨artinGaloisDef_1328, hL⟩ := ConvexMeasureNs1506.convex_measure_le_lem_4044 hS c₁
  obtain ⟨cN, hN⟩ := ConvexMeasureNs134.convex_measure_le_lem_3686 hS c₁
  refine ⟨artinGaloisDef_1328 + cN + 20, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 lo hi hsupp hhi hlh
    J k ν h_inj_hyp_180 h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 h_step_hyp_48318 B' Z h_step_hyp_11636 s h_exp_le_hyp_142 h_sum_hyp_34 D δ hδ hD
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
  have prop_fld_734 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have hR' := h_step_hyp_6722
  unfold ConvexMeasureNs326 ArtinGaloisNs1314 at hR'
  obtain ⟨⟨-, -⟩, -, -, h_step_hyp_55652, -, -, -, -, h_mem_hyp_2592⟩ := hR'
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_2972 : 1 < g.β := by linarith
  have h_le_hyp_13692 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_le_hyp_11818 : (k : ℝ) ≤ sc.T := h_mem_hyp_2636.trans h_le_hyp_13692
  have h_card_le_hyp_88 : (Fintype.card σ : ℝ) ≤ sc.T := h_closed_hyp_32.card_le.trans h_le_hyp_13692
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := σ'.2
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_3136 : (1 : ℝ) ≤ lo := le_trans h_step_hyp_16530 h_le_hyp_11510
  have h_lt_hyp_202 : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_step_hyp_53260
  have h_step_hyp_61424 : 0 ≤ X := mul_nonneg (mul_nonneg h_le_hyp_11494 (by linarith)) val_fld_2864.le
  have h_le_hyp_470 : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [h_step_hyp_53260]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h_step_hyp_16530, h_step_hyp_47444, val_fld_2864]) val_fld_2864.le
    linarith only [this]
  have h_eq_hyp_628 : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_11494
    rw [h_step_hyp_53260]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) val_fld_2864.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [h_le_hyp_470, val_fld_5822]
  have h_le_hyp_8760 : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_le_hyp_470 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul h_eq_hyp_628 h1 (by positivity) h_step_hyp_61424
      _ = X ^ 3 := by ring
  have h_le_hyp_1782 := h_closed_hyp_32.convex_measure_eq_zero_lem_708
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.val_fld_550
  have h_log_le_hyp_54 : 0 ≤ Real.log (2 * H) / sc.ω.Λ := div_nonneg h_log_le_hyp_998 hΛ.le
  have hdiff : ∀ a b : ℤ, (|a| : ℝ) ≤ H → (|b| : ℝ) ≤ H → a ≠ b →
      sc.ω.ConvexMeasureNs2124 (Real.log (2 * H) / sc.ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ (a - b) := by
    intro a b ha hb hab
    have coeff_ne_zero_of_val_lem : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (AnalyticZeroFree.CoreArithmeticNs1702.convex_measure_dvd_of_log_lem sc.ω coeff_ne_zero_of_val_lem) ?_ (fun P _ h => h)
    have h1 : (0 : ℝ) < |((a - b : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast coeff_ne_zero_of_val_lem)
    have h2 : |((a - b : ℤ) : ℝ)| ≤ 2 * H := by
      push_cast
      calc |(a : ℝ) - b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hΛ.le
  have hM2 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω (Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2)
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun i P => ¬ ((P : ℕ) : ℤ) ∣ (ν i.1 - ν i.2))
    fun i hi => hdiff _ _ (h_step_hyp_12624 _) (h_step_hyp_12624 _) fun h => (Finset.mem_filter.1 hi).2 (h_inj_hyp_180 h)
  have hM3 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω (Finset.univ : Finset (Fin k))
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun u P => ¬ ((P : ℕ) : ℤ) ∣ (s - ν u))
    fun u _ => hdiff _ _ h_exp_le_hyp_142 (h_step_hyp_12624 u) (h_sum_hyp_34 u)
  have hM1 := hL c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J ν h_mem_hyp_2636 h_step_hyp_12624 s h_exp_le_hyp_142 B' Z h_step_hyp_11636
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hM1 hM2) hM3) ?_ ?_
  · rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2).card : ℝ) ≤ (k : ℝ) * k := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) (fun i => i.1 ≠ i.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have e1 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ =
        ((k : ℝ) + 1) ^ 2 * (Real.log (2 * H) / sc.ω.Λ) := by ring
    rw [e1]
    nlinarith only [mul_le_mul_of_nonneg_right hcard h_log_le_hyp_54, mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) h_log_le_hyp_54]
  rintro P h_step_hyp_36616 ⟨⟨val_fld_5684, hs1⟩, det_eq_lem_132⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinj : Function.Injective fun u => ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u v huv
    by_contra coeff_ne_zero_of_val_lem
    exact hs1 (v, u) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => coeff_ne_zero_of_val_lem h.symm⟩)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 huv)
  refine ⟨hinj, fun v h => det_eq_lem_132 v (Finset.mem_univ v) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h), ?_⟩
  intro z hz
  have h_step_hyp_31808 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have h_le_hyp_84 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.computable_exists_lem_38 P h_step_hyp_36616).1
  have h_step_hyp_47216 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.combinatorics_graph_le_lem_1502
    nlinarith only [h1, h2, h3, h4, h_step_hyp_48318, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.polynomial_rings_lt_lem_40
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le val_fld_2864.le
    have h_eq_hyp_8490 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith [sc.tot_deg_le_lem_36]
    exact sc.prop_fld_2020.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have h_step_hyp_48100 := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_31808 _
    have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left polynomial_rings_eq_lem_1442 hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := zmod_ne_of_prime_lem_2 (X := fun α o => IsZmodZmodEqPred20 (B' o) (Z o) α) hUX hm
  have h_ideal_hyp_78 : CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) := by
    refine ⟨h_step_hyp_57612, fun α => (h_le_hyp_11748 α).trans ?_⟩
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    exact hle α
  obtain ⟨hx, -, hy⟩ := val_fld_5684 h_step_hyp_8564 E h_ideal_hyp_78
  have hst : ∀ α, ConvexMeasureNs1910 sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := h_closed_hyp_32.convex_measure_eq_lem_2594 α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans h_closed_hyp_32.depth hj)⟩
  have h_ne_zero_hyp_1010 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ coeff_ne_zero_of_val_lem
    obtain ⟨i, -, hi'⟩ := h_closed_hyp_32.supp α j μ coeff_ne_zero_of_val_lem
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi'
    have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 h_ne_zero_hyp_1696.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ coeff_ne_zero_of_val_lem).2]⟩
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have h_le_hyp_11368 : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h_eq_hyp_1636 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.log_le_fld_60, h_le_hyp_11368, core_arithmetic_le_lem_1142]
  have h_le_hyp_12334 : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_11818 h_le_hyp_11494
    linarith only [this, h_le_hyp_4526]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine h_step_hyp_47216 _ (mul_nonneg (by positivity) h_lt_hyp_202) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [h_le_hyp_8126, core_arithmetic_le_lem_1142]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 h_le_hyp_12334 h_lt_hyp_202 (mul_nonneg (by positivity) (by linarith))
    have matrix_linear_eq_lem_9940 : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have matrix_linear_eq_lem_662 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h5, h_le_hyp_8760, hT]
  have h_le_hyp_822 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, core_arithmetic_exists_lem_758, mul_nonneg (sq_nonneg (sc.n : ℝ)) core_arithmetic_exists_lem_758]
    have h2 := mul_le_mul_of_nonneg_right h1 h_lt_hyp_202
    linarith
  have hsq : sumDef_196 sc.n st ≤ Fintype.card σ * m :=
    ConvexMeasureNs134.card_le_lem_180 h_closed_hyp_32.convex_measure_eq_lem_2594 h_closed_hyp_32.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast h_closed_hyp_32.depth) h_le_hyp_8126
  have h_sqrt_hyp_48 : sumDef_196 sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul h_card_le_hyp_88 h_le_hyp_7224 (Nat.cast_nonneg _) val_fld_2864.le
    nlinarith only [this, hsq]
  have h_log_hyp_64 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_closed_hyp_32.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [h_card_le_hyp_88, val_fld_2864, hT]
  have haN : √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_sqrt_hyp_48, h_log_hyp_64, h_card_le_hyp_88, val_fld_5822])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) ≤
      √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584]
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_zmod_eq_hyp_50
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (mvpoly_poly_eq_lem_28 B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z) = 0 := by
        show (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) convex_measure_eq_lem_6780
            (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u))).Y (mvpoly_poly_eq_lem_28 B' Z) ⊞₂
            (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (mvpoly_poly_eq_lem_28 B' Z o).1) = 0
        rw [h1, convex_measure_eq_zero_lem_312, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852]
        show ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _ = 0
        simp [ConvexMeasureNs1988.IsConvexMeasureEqPred134, core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_integral_eq_of_measurable_lem]
    · have h := (hN c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J (ν u) (h_step_hyp_12624 u) B' Z h_step_hyp_11636).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_step_hyp_18182 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) ≤
      √(sumDef_196 sc.n st + Fintype.card σ) := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584]
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_zmod_eq_hyp_50
    · have h0 : (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) = 0 := by
        show ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _ = 0
        simp [ConvexMeasureNs1988.IsConvexMeasureEqPred134, core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_integral_eq_of_measurable_lem]
    · have h := (hN c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J s h_exp_le_hyp_142 B' Z h_step_hyp_11636).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hsize : 8 * √(sc.n : ℝ) * (k * (σ' * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) +
      2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹))) ≤ (P : ℕ) := by
    have val_fld_4070 : 0 ≤ √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹ :=
      add_nonneg (Real.sqrt_nonneg _) hε0
    refine h_step_hyp_47216 _ (mul_nonneg (by positivity) (mul_nonneg core_arithmetic_exists_lem_758 (mul_nonneg h_le_hyp_11494 val_fld_4070))) ?_
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_le_hyp_8126, val_fld_5822])
        _ = sc.T := Real.sqrt_sq val_fld_2864.le
    have mvpoly_poly_eq_lem_1986 : (σ' : ℝ) * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹) ≤ σ' * (4 * sc.T) := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_11494
    have polynomial_rings_eq_lem_4406 := mul_le_mul h_le_hyp_11818 mvpoly_poly_eq_lem_1986 (mul_nonneg h_le_hyp_11494 val_fld_4070) val_fld_2864.le
    have polynomial_rings_eq_lem_3516 := mul_le_mul (show 8 * √(sc.n : ℝ) ≤ 8 * sc.T by linarith) polynomial_rings_eq_lem_4406
      (mul_nonneg core_arithmetic_exists_lem_758 (mul_nonneg h_le_hyp_11494 val_fld_4070)) (by linarith)
    have matrix_linear_eq_lem_9940 : 8 * sc.T * (sc.T * (σ' * (4 * sc.T))) = 32 * (σ' * sc.T ^ 3) := by ring
    have matrix_linear_eq_lem_662 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T ^ 2 * (σ' * sc.T ^ 3) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 3 := mul_nonneg h_le_hyp_11494 (pow_nonneg val_fld_2864.le 3)
    have core_arithmetic_eq_lem_23628 : 100 * (σ' * sc.T ^ 3) ≤ sc.T ^ 2 * (σ' * sc.T ^ 3) := mul_le_mul_of_nonneg_right (by nlinarith only [hT]) h5
    nlinarith only [polynomial_rings_eq_lem_3516, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h5, core_arithmetic_eq_lem_23628, h_le_hyp_8760]
  have hzr : ∀ u, dist (w.A.primeDef_126 P (D.z u))
      (σ' • w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) ≤ δ := by
    intro u
    rw [← MatrixLinearNs110.convex_measure_eq_lem_6320]
    exact (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans (hD u)
  have key := ArtinDedekindLSeries.ConvexMeasureNs1044.convex_measure_prop_of_log_norm_lem_4 w e st sc.n hst h_closed_hyp_32.CombinatoricsGraphNs350 h_closed_hyp_32.le_one hsupp h_le_hyp_3136 hlh hhi h_ne_zero_hyp_1010 P h_step_hyp_8564 h_le_hyp_822
    E h_step_hyp_57612 ν hinj σ' h_le_hyp_11510
    (fun u => w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)))
    (t := (sc.T ^ c₁)⁻¹) (δ₁ := δ)
    (MatrixLinearNs814 := √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ)) hε0 hx hnx s
    (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) hy
    (fun u => w.A.primeDef_126 P (D.z u)) hzr hp hsize z hz
  refine le_trans ?_ key
  have hc0 : (0 : ℝ) ≤ k * (δ + σ' * (sc.T ^ c₁)⁻¹) :=
    mul_nonneg core_arithmetic_exists_lem_758 (add_nonneg hδ (mul_nonneg h_le_hyp_11494 hε0))
  have t1 := mul_le_mul_of_nonneg_left h_step_hyp_18182 hc0
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1872
