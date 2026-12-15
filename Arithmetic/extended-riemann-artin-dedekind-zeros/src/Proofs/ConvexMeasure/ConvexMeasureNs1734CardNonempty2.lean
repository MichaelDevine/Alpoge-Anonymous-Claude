module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1384CombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1384

set_option maxHeartbeats 800000 in
theorem card_nonempty_lem_2 : ∀ c' : ℕ, ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc Θ : ℝ} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
    [Nonempty σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → 1 ≤ Hn →
    ∃ (g : CoreArithmeticNs2422) (Q : σ → ℕ) (_ : ∀ α, NeZero (Q α)), g.β = h ∧ g.η = η ∧ ConvexMeasureNs326 c' sc g ∧
      (g.β * sc.T) ^ c' ≤ sc.G ∧
      PolynomialRingsNs34.ConvexMeasureNs1776 c' sc g e (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) m 0 k₁.toNat 5 q Q
        (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U ∧
        ∀ z : ℝ, (∀ α', Real.log (q α') ≤ z) → Real.log (Q α) ≤ z + Real.log Hn + 10 * Θ) ∧
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) α)) := by
  intro c'
  refine ⟨c' + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc Θ σ Pl h_step_hyp_49496 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t hH h_le_hyp_8786 hSup h_card_eq_hyp_2 hlo
    hU hUT h_le_hyp_10888
  classical
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_mem_hyp_1064 : 1 ≤ sc.T ^ (c' + 1) := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : 1 ≤ h := h_mem_hyp_1064.trans h_le_hyp_8786.polynomial_rings_le_lem_1844
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := by nlinarith
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hΘ : Real.log sc.T ≤ Θ := h_le_hyp_8786.log_le_lem_1572
  have h_le_hyp_6660 : 0 ≤ Θ := h_log_le_hyp_614.trans hΘ
  have h_eq_hyp_9586 : (h * sc.T) ^ (c' + 1) ≤ sc.lo := h_le_hyp_8786.convex_measure_le_lem_1784
  have h_le_hyp_11368 : 1 ≤ sc.Y := ((one_le_pow₀ h_mem_hyp_2814).trans h_eq_hyp_9586).trans (combinatorics_graph_le_lem_1604 sc)
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have h_log_hyp_176 : (c' : ℝ) * Real.log (h * sc.T) ≤ Θ := by
    have h1 : ((c' + 1 : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (h_eq_hyp_9586.trans (combinatorics_graph_le_lem_1604 sc))
    have h2 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_mem_hyp_2814
    push_cast at h1
    nlinarith [h_le_hyp_8786.log_le_fld_64]
  have deriv_coeff_nat_deg_le_lem_6 : (h * sc.T) ^ c' ≤ Real.exp Θ := by
    calc (h * sc.T) ^ c' = Real.exp (c' * Real.log (h * sc.T)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_log_hyp_176
  have h_step_hyp_32994 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_le_hyp_8786.log_le_fld_74
  have h_le_hyp_5486 : sc.T ^ (1 / 100 : ℝ) ≤ Real.exp Θ := by
    rw [Real.rpow_def_of_pos val_fld_2864]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h_step_hyp_45116 : sc.T ≤ Real.exp Θ := by
    calc sc.T = Real.exp (Real.log sc.T) := (Real.exp_log val_fld_2864).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hΘ
  have h_dvd_hyp_98 : (8 : ℝ) ≤ Real.exp Θ := by linarith
  have h_le_hyp_8810 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have hr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have polynomial_rings_eq_lem_774 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have h_log_hyp_70 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (polynomial_rings_eq_lem_774 α)
  have h_card_hyp_30 : 0 ≤ ((c' + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_614
  have h_log_le_hyp_776 : Real.log Hn ≤ U := by
    have := hU α₀
    have := h_log_hyp_70 α₀
    linarith
  have hUle : U ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by linarith
  have h_step_hyp_47216 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 100 := by
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1000 ≤ 5000))) h_le_hyp_8786.polynomial_rings_exists_lem_300.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hTs : sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    generalize sc.T ^ (1 / 1000 : ℝ) = s at h2 hTs hs0 ⊢
    rw [hTs]
    have h4 : s * 100 ≤ s ^ 1000 := by
      have h5 : (100 : ℝ) ≤ 2 ^ 999 := by
        calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc s * 100 ≤ s * 2 ^ 999 := by gcongr
        _ ≤ s * s ^ 999 := by gcongr
        _ = s ^ 1000 := by ring
    linarith
  obtain ⟨H, h_step_hyp_47006⟩ : ∃ H : ℝ, H = Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := ⟨_, rfl⟩
  have h_le_hyp_1410 : (0 : ℝ) ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfl : (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have h_le_hyp_1782 : 1 ≤ H := by rw [h_step_hyp_47006]; linarith
  have h_le_hyp_196 : H ≤ 2 * Hn * sc.T ^ (1 / 100 : ℝ) := by rw [h_step_hyp_47006]; nlinarith
  have h_log_hyp_368 : Real.log H ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 : Real.log H ≤ Real.log 2 + Real.log Hn + (1 / 100) * Real.log sc.T := by
      calc Real.log H ≤ Real.log (2 * Hn * sc.T ^ (1 / 100 : ℝ)) := Real.log_le_log (by linarith) h_le_hyp_196
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow val_fld_2864]
    have h2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : ℕ, E = ⌈H * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hp1 : 1 ≤ (h * sc.T) ^ c' := one_le_pow₀ h_mem_hyp_2814
  have hB1 : 1 ≤ H * (h * sc.T) ^ c' := one_le_mul_of_one_le_of_one_le h_le_hyp_1782 hp1
  have val_fld_2826 : H * (h * sc.T) ^ c' ≤ E := by rw [h_step_hyp_46612]; exact Nat.le_ceil _
  have val_fld_1674 : (E : ℝ) ≤ 2 * (H * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H * (h * sc.T) ^ c')
    rw [h_step_hyp_46612]
    linarith
  have h_le_hyp_8260 : (E : ℝ) ≤ 4 * Hn * (Real.exp Θ * Real.exp Θ) := by
    have h1 : H * (h * sc.T) ^ c' ≤ (2 * Hn * Real.exp Θ) * Real.exp Θ := by
      refine mul_le_mul (h_le_hyp_196.trans ?_) deriv_coeff_nat_deg_le_lem_6 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h_le_hyp_5486 (by linarith)
    linarith
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℕ, M = ⌈Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have h_not_hyp_54 : 1 ≤ Real.exp (max lo 0) := Real.one_le_exp (le_max_right _ _)
  have h_le_hyp_8340 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_le_hyp_11368
  have val_fld_2436 : 1 ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_not_hyp_54 h_le_hyp_8340) hp1
  have hM1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ M := by rw [h_step_hyp_22732]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 2 * (Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c')
    rw [h_step_hyp_22732]
    linarith
  have h_step_hyp_39898 : (M : ℝ) ≤ 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) := by
    have h1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤
        Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (max_le hlo (by linarith))) h_step_hyp_32994 (by positivity)
        (by positivity)) deriv_coeff_nat_deg_le_lem_6 (by positivity) (by positivity)
    linarith
  have h_step_hyp_26924 : (1 : ℝ) ≤ E := hB1.trans val_fld_2826
  have h_le_hyp_960 : 1 ≤ E := by exact_mod_cast h_step_hyp_26924
  have h_card_le_hyp_86 : (1 : ℝ) ≤ M := val_fld_2436.trans hM1
  have h_le_hyp_7658 : 1 ≤ M := by exact_mod_cast h_card_le_hyp_86
  obtain ⟨F, h_step_hyp_33128⟩ : ∃ F : σ → ℕ, F = fun α => if e.IsSchemesCurvesEqPred360 α then E else 1 := ⟨_, rfl⟩
  have val_fld_1424 : ∀ α, 1 ≤ F α := fun α => by rw [h_step_hyp_33128]; dsimp only; split_ifs <;> omega
  have hFE : ∀ α, F α ≤ E := fun α => by rw [h_step_hyp_33128]; dsimp only; split_ifs <;> omega
  have h_step_hyp_4256 : ∀ π, F (e.up π) = E := fun π => by
    have hu : e.IsSchemesCurvesEqPred360 (e.up π) := ⟨π, rfl⟩
    rw [h_step_hyp_33128]; simp [hu]
  have h_step_hyp_13520 : ∀ π, F (e.lo π) = 1 := fun π => by
    have hn : ¬ e.IsSchemesCurvesEqPred360 (e.lo π) := by
      rintro ⟨π', h'⟩
      simp [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo] at h'
    rw [h_step_hyp_33128]; simp [hn]
  have h_step_hyp_41590 : ∀ α, (1 : ℝ) ≤ F α := fun α => by exact_mod_cast val_fld_1424 α
  have h_step_hyp_35320 : ∀ α, (F α : ℝ) ≤ E := fun α => by exact_mod_cast hFE α
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q : σ → ℕ, Q = fun α => q α * M * F α := ⟨_, rfl⟩
  have matrix_linear_eq_lem_12664 : ∀ α, (Q α : ℝ) = q α * M * F α := fun α => by rw [h_step_hyp_55996]; push_cast; ring
  have h_step_hyp_15990 : ∀ α, NeZero (Q α) := fun α => ⟨by
    rw [h_step_hyp_55996]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne _) (by omega)) (by have := val_fld_1424 α; omega)⟩
  have h_step_hyp_5328 : ∀ α, (M : ℝ) ≤ Q α := fun α => by
    rw [matrix_linear_eq_lem_12664]
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q α * M * F α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_774 α) (Nat.cast_nonneg M)) (h_step_hyp_41590 α) zero_le_one
          (by positivity)
  have h_lt_hyp_742 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [h_step_hyp_5328 α]
  have h_step_hyp_56302 : ∀ α, Real.log (Q α) ≤ Real.log (q α) + Real.log Hn + 8 * Θ := by
    intro α
    have hb : (Q α : ℝ) ≤ q α * Hn * Real.exp (8 * Θ) := by
      rw [matrix_linear_eq_lem_12664]
      have h1 : (M : ℝ) * F α ≤
          2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) :=
        mul_le_mul h_step_hyp_39898 ((h_step_hyp_35320 α).trans h_le_hyp_8260) (by positivity) (by positivity)
      have h2 : Real.exp (8 * Θ) =
          Real.exp Θ * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) := by
        simp only [← Real.exp_add]; ring_nf
      have h0 : 0 ≤ Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) ≤
          Hn * Real.exp (8 * Θ) := by
        rw [h2]
        calc 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ))
            = 8 * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) := by ring
          _ ≤ Real.exp Θ * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) :=
            mul_le_mul_of_nonneg_right h_dvd_hyp_98 h0
          _ = _ := by ring
      calc (q α : ℝ) * M * F α = q α * (M * F α) := by ring
        _ ≤ q α * (Hn * Real.exp (8 * Θ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith [polynomial_rings_eq_lem_774 α])
        _ = _ := by ring
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by linarith [polynomial_rings_eq_lem_774 α]
    have h_lt_hyp_172 : (0 : ℝ) < Hn := by linarith
    calc Real.log (Q α) ≤ Real.log (q α * Hn * Real.exp (8 * Θ)) := Real.log_le_log (h_lt_hyp_742 α) hb
      _ = _ := by
        rw [Real.log_mul (mul_pos polynomial_rings_eq_lem_1442 h_lt_hyp_172).ne' (Real.exp_pos _).ne', Real.log_mul polynomial_rings_eq_lem_1442.ne' h_lt_hyp_172.ne',
          Real.log_exp]
  have h_le_hyp_1918 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [h_step_hyp_56302 α, hU α]
  have h_step_hyp_20778 : ∀ α, max lo 0 ≤ Real.log (Q α) := fun α => by
    calc max lo 0 = Real.log (Real.exp (max lo 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (Q α) := by
        refine Real.log_le_log (Real.exp_pos _) ?_
        have h1 : Real.exp (max lo 0) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_le_hyp_8340 hp1)
        linarith [h_step_hyp_5328 α]
  have h_le_hyp_14008 : (50 : ℝ) ≤ Θ := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sc.T :=
      le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000))) h_le_hyp_8786.polynomial_rings_exists_lem_300.1
    have h2 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log sc.T := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have h_lt_hyp_1032 : 0 < η := h_le_hyp_8786.val_fld_6058
  have h_le_hyp_1548 : η ≤ 1 / 50 := by
    have h1 := h_le_hyp_8786.prop_fld_1322
    have h2 : Θ ^ (-((c' + 1 : ℕ) : ℝ)) = (Θ ^ (c' + 1))⁻¹ := by
      rw [Real.rpow_neg h_le_hyp_6660, Real.rpow_natCast]
    have h3 : Θ ≤ Θ ^ (c' + 1) := by
      calc Θ = Θ ^ 1 := (pow_one Θ).symm
        _ ≤ Θ ^ (c' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2] at h1
    calc η ≤ (Θ ^ (c' + 1))⁻¹ := h1
      _ ≤ Θ⁻¹ := inv_anti₀ (by linarith) h3
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_14008
  have h_exp_le_hyp_98 : Real.exp ((k₁.toNat : ℕ) * η) ≤ 1.9 := by
    rcases le_or_gt 0 k₁ with hk | hk
    · have hc : ((k₁.toNat : ℕ) : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hc]
      exact hH.ratio
    · have hc : k₁.toNat = 0 := Int.toNat_eq_zero.2 hk.le
      rw [hc]
      norm_num
  have h_le_hyp_7728 : ((k₁.toNat : ℕ) : ℝ) * η ≤ 1 := by
    have h1 := Real.add_one_le_exp (((k₁.toNat : ℕ) : ℝ) * η)
    linarith
  have h_step_hyp_44966 : sc.T⁻¹ ≤ η := by
    calc sc.T⁻¹ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ ≤ η := h_le_hyp_8786.prop_fld_2004
  have h_abs_le_hyp_20 : ((k₁.toNat : ℕ) : ℝ) ≤ sc.T := by
    have h1 : ((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left h_step_hyp_44966 (Nat.cast_nonneg _)).trans h_le_hyp_7728
    calc ((k₁.toNat : ℕ) : ℝ) = (((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹) * sc.T := by field_simp
      _ ≤ 1 * sc.T := mul_le_mul_of_nonneg_right h1 val_fld_2864.le
      _ = sc.T := one_mul _
  have h_step_hyp_29474 : sc.T ^ c' ≤ sc.T ^ (c' + 1) := pow_le_pow_right₀ val_fld_5822 (Nat.le_succ c')
  have h_le_hyp_11448 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (c' + 1) := pow_le_pow_right₀ h_mem_hyp_2814 (Nat.le_succ c')
  have hinv : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_step_hyp_29474
  subst h_step_hyp_47006
  refine ⟨⟨h, η, k₁.toNat, infPlaceFinPlaceDiscrDef, h_lt_hyp_1032, h_le_hyp_1548⟩, Q, h_step_hyp_15990, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨h_le_hyp_8786.tot_deg_le_lem_36.trans hinv, h_le_hyp_8786.prop_fld_1580⟩, h_abs_le_hyp_20, h_exp_le_hyp_98.trans (by linarith), ?_, ?_, ?_, h_le_hyp_8786.prop_fld_1294, ?_,
      h_le_hyp_8786.artin_galois_le_lem_1012⟩
    · exact (pow_le_pow_right₀ val_fld_5822 (Nat.le_succ c')).trans h_le_hyp_8786.polynomial_rings_le_lem_1844
    · exact h_le_hyp_11448.trans h_le_hyp_8786.convex_measure_le_lem_1784
    · exact h_le_hyp_11448.trans h_le_hyp_8786.prop_fld_1558
    · intro P hP
      obtain ⟨p1, p2⟩ := h_le_hyp_8786.thin P hP
      refine ⟨p1, p2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact h_le_hyp_11448.trans h_le_hyp_8786.prop_fld_2206
  ·
    have h_step_hyp_43328 : (sc.T ^ c' : ℝ) ≤ M := by
      have h1 : sc.T ^ c' ≤ (h * sc.T) ^ c' := pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740) c'
      have h2 : (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h_not_hyp_54 h_le_hyp_8340)
      linarith
    refine ⟨by norm_num, by norm_num; linarith, by simp, ?_, hH.combinatorics_graph_le_lem_680, fun α => (convex_measure_le_lem_3178 (hH.ok α)).1,
      fun α => (convex_measure_le_lem_3178 (hH.ok α)).2, fun α => convex_measure_prop_lem_36 (hH.ok α) hH.prop_fld_644 _ rfl rfl rfl,
      fun α j μ coeff_ne_zero_of_val_lem => convex_measure_exists_lem_166 (hH.ok α) hH.prop_fld_644 _ rfl rfl coeff_ne_zero_of_val_lem,
      convex_measure_prop_lem_1774 e hH.ideal_prime_card_le_lem_2 hH.core_arithmetic_le_lem_2526 hH.CombinatoricsGraphNs350, ?_, ?_, ?_, ?_, ?_, h_le_hyp_1782, h_log_hyp_368, h_le_hyp_8786.prop_fld_500.trans hr⟩
    · have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
      push_cast
      linarith
    · intro α
      have h1 : (m : ℝ) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) := by
        have h2 := h_card_eq_hyp_2 α
        have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        push_cast at h2
        linarith
      calc ((5 : ℕ) : ℝ) ^ m * sc.T ^ c' = Real.exp (m * Real.log 5 + c' * Real.log sc.T) := by
            rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
        _ ≤ Real.exp (Real.log (q α)) := Real.exp_le_exp.2 h1
        _ = q α := Real.exp_log (by linarith [polynomial_rings_eq_lem_774 α])
    · intro α
      rw [matrix_linear_eq_lem_12664]
      calc (q α : ℝ) * sc.T ^ c' ≤ q α * M := mul_le_mul_of_nonneg_left h_step_hyp_43328 (by positivity)
        _ ≤ q α * M * F α := le_mul_of_one_le_right (by positivity) (h_step_hyp_41590 α)
    · intro α
      have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h_not_hyp_54
      dsimp only
      linarith [h_step_hyp_5328 α]
    · intro α
      linarith [h_le_hyp_1918 α]
    · intro π
      dsimp only
      rw [matrix_linear_eq_lem_12664, matrix_linear_eq_lem_12664, h_step_hyp_4256, h_step_hyp_13520]
      have h_step_hyp_20832 : (q (e.lo π) : ℝ) ≤ q (e.up π) := by
        have h1 := hH.abelian_heights_eq_lem_3072 π
        have h2 : (1 : ℝ) ≤ Hn * J := one_le_mul_of_one_le_of_one_le h_le_hyp_10888 (by linarith [hH.combinatorics_graph_le_lem_480])
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [polynomial_rings_eq_lem_774 (e.lo π)] : (0 : ℝ) ≤ q (e.lo π))
        linarith
      push_cast
      calc (Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c' * 1 * (q (e.lo π) * M * 1)
          = ((Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c') * (q (e.lo π) * M) := by ring
        _ ≤ E * (q (e.up π) * M) :=
          mul_le_mul val_fld_2826 (mul_le_mul_of_nonneg_right h_step_hyp_20832 (by positivity)) (by positivity) (by positivity)
        _ = q (e.up π) * M * E := by ring
  · exact fun α => ⟨(le_max_left _ _).trans (h_step_hyp_20778 α), h_le_hyp_1918 α, fun z hz => by linarith [h_step_hyp_56302 α, hz α]⟩
  · exact fun α => (hSup _ (hH.ok α)).1 (Q α) ((le_max_left _ _).trans (h_step_hyp_20778 α)) (by linarith [h_le_hyp_1918 α])

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
