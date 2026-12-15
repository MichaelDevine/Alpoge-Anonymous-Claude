module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18
public import Proofs.CombinatoricsGraph.PairSumExists184
public import Proofs.ConvexMeasure.PairSumLe522
public import Proofs.CombinatoricsGraph.PairCombinatoricsGraphEq
public import Proofs.ConvexMeasure.PairConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1218

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846 ArtinDedekindLSeries.Pair

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem convex_measure_le_lem_1212 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 8 := by
  have matrix_linear_eq_lem_8308 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [matrix_linear_eq_lem_8308]
  have mvpoly_poly_eq_lem_1986 := schemes_curves_mem_lem_232 (c := 16) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

private theorem convex_measure_le_lem_298 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 3)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have matrix_linear_eq_lem_9940 : -((1 / 3 : ℝ) ^ 3) = -(1 / 27) := by norm_num
  rw [matrix_linear_eq_lem_9940]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add val_fld_2864, Real.rpow_sub val_fld_2864, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le, mul_assoc, ← Real.rpow_add val_fld_2864]
    norm_num
  have mvpoly_poly_eq_lem_1986 := schemes_curves_mem_lem_232 (c := 3) hT (u := -(1 / 2)) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have polynomial_rings_eq_lem_4406 := schemes_curves_mem_lem_232 (c := 9) hT (u := 2 / 1000 - 1) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have polynomial_rings_eq_lem_3516 := schemes_curves_mem_lem_232 (c := 48) hT (u := 3 / 1000 - 21) (v := -(1 / 27)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

theorem convex_measure_prop_of_log_card_lem_28 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α))
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α)) (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) :
    sc.ω.ConvexMeasureNs2124 (ConvexMeasureNs1482.tendstoDef sc 5 / 8) fun P =>
      ∀ E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
        (∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w.A.primeDef_126 P (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A)))
          ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A)) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  classical
  obtain ⟨val_fld_5458, h_le_hyp_15186, h_le_hyp_14096⟩ := mvpoly_poly_supp_mem_lem_114
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_5458
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_hyp_57466
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_44200
  have polynomial_rings_lt_lem_106 : 1 ≤ a := Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) val_fld_5458) (by norm_num)
  have h_step_hyp_62530 : (N : ℝ) ≤ a := hnm
  have hwt : ∀ α : Φ × Fin (r + 1), (ArtinDedekindLSeries.Pair.wt ρ₀ α : ℝ) ≤ a := fun α => by
    refine le_trans ?_ hρ
    simp only [ArtinDedekindLSeries.Pair.wt, NNReal.coe_add, NNReal.coe_natCast]
    gcongr
    exact_mod_cast Nat.sub_le r α.2
  have hr1 : (r : ℝ) + 1 ≤ 2 * a := by
    have : (r : ℝ) ≤ a := le_trans (by simp) hρ
    linarith
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_49020 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ a := fun P hP => by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 (sc.computable_exists_lem_38 P hP).2
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ a := h_le_hyp_15186
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω
    (convex_measure_eq_of_log_card_lem_22 ⟨val_fld_5458, h_le_hyp_15186, h_le_hyp_14096⟩ v ρ₀ hρ J diff_on_diff_exists_lem_8 hnm X A h_step_hyp_31534)
    (zmod_ne_of_card_lem_2 ⟨val_fld_5458, h_le_hyp_15186, h_le_hyp_14096⟩ v J hnm X A h_step_hyp_31534)) (by simpa [ConvexMeasureNs1482.tendstoDef] using convex_measure_le_lem_1212 val_fld_5458) ?_
  rintro P h_step_hyp_36616 ⟨val_fld_5610, val_fld_1540⟩ E hE h_step_hyp_42726
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
  obtain ⟨E₁, h_step_hyp_36020, h_step_hyp_38756, h_step_hyp_60510⟩ := prime_zmod_eventually_lem X A h_step_hyp_31534 E hE h_step_hyp_42726
  obtain ⟨h_step_hyp_23638, hA, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_36020
  have h_mem_hyp_3406 := matrix_linear_eq_of_zmod_lem_106 v h_step_hyp_36020
  obtain ⟨hI, hU⟩ := combinatorics_graph_eq_of_zmod_lem_84 h_mem_hyp_3406
  let κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ sc.n) := fun α z => (((z.val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  let E' : Φ × Fin (r + 1) → towerBound → ZMod ((P : ℕ) ^ sc.n) := fun α o => absZmodZmodDef_2 v (E₁ o) α + κ α (A o α)
  have h_step_hyp_49948 : ∀ α, MatrixLinearNs1134 (E' α) := fun α => by
    obtain ⟨hF, -, hi⟩ := convex_measure_iff_lem_102.1 (hU α)
    exact (Indep.wittSubspaceDef_454 hF hi fun c => Equiv.addRight (κ α c)).1
  have h_step_hyp_52334 : ∀ α, card_abs_prod_le_lem (fun o => E' α o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o' => IsZmodZmodEqPred2 (A o') (polynomial_rings_eq_lem_6924 v (lift (X o'))) α) o) ≤
      3 * (sc.T ^ 4)⁻¹ := fun α => by
    have h := combinatorics_graph_ne_of_abs_zmod_lem v core_arithmetic_eq_lem_15176 X A h_step_hyp_31534 E₁ (q₀ := ∑ β, (Q' β : ℝ))
      (fun β => Finset.single_le_sum (fun β _ => Nat.cast_nonneg (Q' β)) (Finset.mem_univ β)) h_step_hyp_60510 α
    refine le_trans h (combinatorics_graph_le_lem_2408 val_fld_5458 h_step_hyp_44200 h_le_hyp_14096 sc.polynomial_rings_lt_lem_40 sc.prop_fld_2020 ?_ ?_)
    · have h_step_hyp_60502 : 0 ≤ sc.τ / sc.T := by positivity
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_right h_step_hyp_62530 h_step_hyp_60502) (by positivity) (by positivity)
    · have h_step_hyp_19758 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hsum : ((r : ℝ) + 1) * 3 ^     r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by
        rw [Finset.mul_sum]
        calc ∑ β, ((r : ℝ) + 1) * 3 ^ r * (Q' β : ℝ) ≤ ∑ _β : Φ × Fin (r + 1), Q α * (sc.T ^ (10 : ℕ))⁻¹ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [le_mul_inv_iff₀ (by positivity)]
              nlinarith [hQ α β]
          _ = N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by simp [h_step_hyp_57466]
      have h_step_hyp_48100 : (sc.T ^ (10 : ℕ))⁻¹ = sc.T ^ (-(10 : ℝ)) := by
        rw [Real.rpow_neg val_fld_2864.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ h_step_hyp_19758]
      calc ((r : ℝ) + 1) * 3 ^ r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := hsum
        _ ≤ a * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by gcongr
        _ = a * sc.T ^ (-(10 : ℝ)) * Q α := by rw [h_step_hyp_48100]; ring
  have prop_fld_854 : ∀ α, dist (w.A.primeDef_126 P ((J α).Y fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α))
      (w.cone_2 P sc.n (g α) (E' α)) ≤ 3 / sc.T := fun α => val_fld_1540 α (E' α) (h_step_hyp_49948 α) (h_step_hyp_52334 α)
  have h_step_hyp_34548 := (convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA
  have hA' : ∀ α, Loc fun o => A o α := fun α => (h_step_hyp_34548.1 α).1
  have h_step_hyp_22430 : core_arithmetic_prop_lem_1546 Finset.univ (fun α => ArtinDedekindLSeries.Pair.wt ρ₀ α • w.cone_2 P sc.n (g α) (E' α)) ⊞₂
        coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (ArtinDedekindLSeries.Pair.wt ρ₀) =
      (w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (fun α => primeZmodDef_20 (w.sys P h7) sc.n (ArtinDedekindLSeries.Pair.wt ρ₀ α • g α) (E' α)) ⊞₂
        coreArithmeticDef_1216 (w.core P).W' (fun α o => A o α) (ArtinDedekindLSeries.Pair.wt ρ₀)) := by
    rw [Core.convex_measure_eq_lem_510, AnalyticZeroFree.convex_measure_eq_lem_4208 (w.core P), AnalyticZeroFree.convex_measure_exists_lem_82 _ (w.core P) hA']
    congr 1
    congr 1
    funext α
    simp only [CombinatoricsGraphNs232.cone_2, h7, ↓reduceDIte]
    rw [Cone.artin_galois_mem_lem_746 (w.sys P h7) (hst α) _ (h_step_hyp_49948 α), Core.convex_measure_eq_zero_lem_566]
  have h_le_hyp_9386 := convex_measure_eq_of_prime_zmod_lem_36 (w := w) P h7 sc.n ρ₀ hst hg (fun o => absZmodZmodDef_2 v (E₁ o)) A hI hU κ
  have h_eq_hyp_8636 := convex_measure_prop_of_prime_zmod_lem_16 (w := w) P h7 sc.n v ρ₀ hst E₁ h_step_hyp_23638 A hA
  have ht' : ((r : ℝ) + 1) * (2 * N * (sc.τ / sc.T)) ≤ sc.T ^ (-(84 : ℝ)) := by
    have h_step_hyp_60502 : 0 ≤ sc.τ / sc.T := by positivity
    refine le_trans ?_ (combinatorics_graph_le_lem_1028 val_fld_5458 h_step_hyp_44200 h_le_hyp_14096 sc.polynomial_rings_lt_lem_40 sc.prop_fld_2020 h_le_hyp_8702)
    have : 2 * (N : ℝ) * (sc.τ / sc.T) ≤ 2 * a * (sc.τ / sc.T) := by gcongr
    exact mul_le_mul hr1 this (by positivity) (by positivity)
  have h_step_hyp_22320 : sc.T ^ (-(84 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (one_le_pow₀ (by norm_num)) val_fld_5458) (by norm_num)
  have hD := combinatorics_graph_prop_of_prime_zmod_lem_6 (w := w) P sc.n v (IsZmodEqPred18 ρ₀ g) (fun φ i => combinatorics_graph_eq_lem_3096 (hst (φ, i)) _)
    (ϱ := a) (fun φ i m μ => by
      simp only [IsZmodEqPred18, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have h1 : ((g (φ, i) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hg (φ, i) m μ
      have h2 := hwt (φ, i)
      simp only [ArtinDedekindLSeries.Pair.wt] at h2
      have h3 : (0 : ℝ) ≤ ((g (φ, i) m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith [NNReal.coe_nonneg ((((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀))])
    E₁ E h_step_hyp_23638 hE (t := 2 * N * (sc.τ / sc.T)) (by positivity) (le_trans ht' h_step_hyp_22320) h_step_hyp_38756
  have h12 : dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => ArtinDedekindLSeries.Pair.wt ρ₀ α •
        w.A.primeDef_126 P ((J α).Y fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α)) ⊞₂
          coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (ArtinDedekindLSeries.Pair.wt ρ₀))
      (core_arithmetic_prop_lem_1546 Finset.univ (fun α => ArtinDedekindLSeries.Pair.wt ρ₀ α • w.cone_2 P sc.n (g α) (E' α)) ⊞₂
        coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (ArtinDedekindLSeries.Pair.wt ρ₀)) ≤ a * a * 3 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc ∑ α ∈ Finset.univ, dist (ArtinDedekindLSeries.Pair.wt ρ₀ α •
            w.A.primeDef_126 P ((J α).Y fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α))
            (ArtinDedekindLSeries.Pair.wt ρ₀ α • w.cone_2 P sc.n (g α) (E' α))
        ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), a * (3 / sc.T) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          exact mul_le_mul (hwt α) (prop_fld_854 α) dist_nonneg (by linarith)
      _ = N * (a * (3 / sc.T)) := by simp [h_step_hyp_57466]
      _ ≤ a * (a * (3 / sc.T)) := by gcongr
      _ = a * a * 3 / sc.T := by ring
  have h_step_hyp_31432 : dist ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E₁ v ⊞₂ primeZmodDef_56 P ρ₀ A))
      ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A)) ≤
      dist ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E₁ v))
        ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v)) := by
    rw [Core.convex_measure_eq_lem_510, Core.convex_measure_eq_lem_510]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have h_step_hyp_40168 : core_arithmetic_prop_lem_1546 Finset.univ (fun α => ArtinDedekindLSeries.Pair.wt ρ₀ α • w.cone_2 P sc.n (g α) (E' α)) ⊞₂
        coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (ArtinDedekindLSeries.Pair.wt ρ₀) =
      (w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E₁ v ⊞₂ primeZmodDef_56 P ρ₀ A) :=
    h_step_hyp_22430.trans ((congrArg (w.core P).convexMeasureDef_4 h_le_hyp_9386).trans (congrArg (w.core P).convexMeasureDef_4 h_eq_hyp_8636.symm))
  have h_log_le_hyp_12 : 0 ≤ (sc.n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hk := combinatorics_graph_le_lem_1036 val_fld_5458 h_step_hyp_44200 (by positivity) ht' h_log_le_hyp_12 (h_step_hyp_49020 P h_step_hyp_36616)
  have h_step_hyp_37940 : (Fintype.card Φ : ℝ) ≤ a := by
    refine le_trans ?_ h_step_hyp_62530
    rw [h_step_hyp_57466, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [show (0 : ℝ) ≤ Fintype.card Φ from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
  have hz : (Fintype.card Φ : ℝ) * (4 * a * (r + 1) *
      artinGaloisDef_72 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P)) ≤ 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by
    have h_le_hyp_5262 : 0 ≤ artinGaloisDef_72 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P) := Real.sqrt_nonneg _
    calc (Fintype.card Φ : ℝ) * (4 * a * (r + 1) * artinGaloisDef_72 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P))
        ≤ a * (4 * a * (2 * a) * (2 * sc.T ^ (-(21 : ℝ)))) := by gcongr
      _ = 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by ring
  rw [h_step_hyp_40168] at h12
  have hfin := convex_measure_le_lem_298 val_fld_5458 h_step_hyp_44200 val_fld_5610 h12 (le_trans (le_trans h_step_hyp_31432 hD) hz)
  have h_eq_hyp_6180 := dist_triangle4 (w.A.primeDef_126 P (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A)))
    (core_arithmetic_prop_lem_1546 Finset.univ (fun α => ArtinDedekindLSeries.Pair.wt ρ₀ α •
        w.A.primeDef_126 P ((J α).Y fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α)) ⊞₂
          coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (ArtinDedekindLSeries.Pair.wt ρ₀))
    (core_arithmetic_prop_lem_1546 Finset.univ (fun α => ArtinDedekindLSeries.Pair.wt ρ₀ α • w.cone_2 P sc.n (g α) (E' α)) ⊞₂
        coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (ArtinDedekindLSeries.Pair.wt ρ₀))
    ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A))
  rw [h_step_hyp_40168] at h_eq_hyp_6180
  have matrix_linear_eq_lem_9940 : ConvexMeasureNs1482.tendstoDef sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [matrix_linear_eq_lem_9940]
  exact h_eq_hyp_6180.trans hfin


end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1218
