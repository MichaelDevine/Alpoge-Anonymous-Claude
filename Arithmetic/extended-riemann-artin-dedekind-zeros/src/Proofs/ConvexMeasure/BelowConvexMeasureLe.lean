module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
public import Proofs.ConvexMeasure.ConvexMeasureNs840LogLeInj
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Below

open ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_le_lem_3474 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {R δ : ℝ}
    (l : List w.A.M.F) (h : ∀ x ∈ l, ∃ u : w.A.M.F, ConvexMeasureExactNs u R ∧ dist u x ≤ δ) :
    ∃ u : w.A.M.F, ConvexMeasureExactNs u (l.length * R) ∧ dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨0, by simpa using ConvexMeasureNs2096.convex_measure_le_lem_2760 (le_refl (0:ℝ)), by simp⟩
  | cons a t ih =>
    obtain ⟨u, hu, hd⟩ := h a (by simp)
    obtain ⟨u', hu', hd'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ⊞₂ u', ?_, ?_⟩
    · have := hu.box hu'
      simp only [List.length_cons, Nat.cast_succ]
      convert this using 1; ring
    · simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc dist (u ⊞₂ u') (a ⊞₂ t.foldr (· ⊞₂ ·) 0) ≤ dist u a + dist u' (t.foldr (· ⊞₂ ·) 0) := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
        _ ≤ δ + t.length * δ := add_le_add hd hd'
        _ = (t.length + 1) * δ := by ring

theorem combinatorics_graph_eq_of_log_abs_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : ∀ X : towerBound → Γ, MatrixLinearNs1134 X → ∀ i < m, H (fun o => IsConvexMeasureLePred98 v i (T (X o))) ≤ σ ^ 2) :
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul c (convexMeasureDef_10 (w := w) m v T)) (c * (m * (20 * σ * (1 + Real.log (σ / δ))))) (c * (m * δ)) := by
  intro X hX
  have hl : ∀ x ∈ ((Finset.range m).toList.map fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))),
      ∃ u : w.A.M.F, ConvexMeasureExactNs u (20 * σ * (1 + Real.log (σ / δ))) ∧ dist u x ≤ δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < m := by simpa using hi
    obtain ⟨y, hy, h_step_hyp_37684, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (Z := fun o => IsConvexMeasureLePred98 v i (T (X o)))
      (Loc.comp hX.1 (fun x => IsConvexMeasureLePred98 v i (T x))) hσ hδ hδ₁ (hH X hX i hi')
    exact ⟨y, hy.range, h_step_hyp_37684⟩
  obtain ⟨u, hu, hd⟩ := convex_measure_le_lem_3474 _ hl
  have hlen : (((Finset.range m).toList.map fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))).length : ℝ) = m := by
    simp
  rw [hlen] at hu hd
  refine ⟨c • u, ?_, ?_⟩
  · simpa [mul_assoc] using hu.smul c
  · show dist (c • u) (c • convexMeasureDef_194 v T X) ≤ _
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left hd c.2

theorem convex_measure_prop_of_log_inj_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {IsMatrixLinearNePred4 : ℝ} (h1 : 1 ≤ IsMatrixLinearNePred4) (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4)
    (v : Node2) (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (h_lt_hyp_2044 : κ * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ σ ^ 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul c (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (c * (m * (20 * σ * (1 + Real.log (σ / δ)))))
      (c * (m * δ)) :=
  combinatorics_graph_eq_of_log_abs_lem v _ c hσ hδ hδ₁ fun X hX i _ =>
    (log_card_sum_le_lem_82 hX.1 (fun ω ω' h => by simp only [h])).trans
      ((ConvexMeasureNs840.log_le_of_inj_abs_lem hinj h1 hR X hX).trans h_lt_hyp_2044)

theorem convex_measure_prop_of_log_inj_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} (hc : 1 ≤ c)
    {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0} {i₀ kl val_fld_1420 : ℕ}
    (h_step_hyp_45532 : ConvexMeasureNs2232 8 c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420)
    {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    {IsMatrixLinearNePred4 : ℝ} (h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (h_step_hyp_37910 : Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2)
    {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) (hϖ : 0 < (ϖ : ℝ))
    {sc' : CoreArithmeticNs3364} (hT : sc'.T = sc.T) (v : Node2) :
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc' 2) := by
  have hΘ : (100 : ℝ) ≤ Θ := h_step_hyp_45532.core_arithmetic_le_lem_686
  have hm1 : 1 ≤ m := h_step_hyp_45532.prop_fld_1336
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_hyp_45532.prop_fld_800) h_step_hyp_45532.r_le
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := h_step_hyp_45532.val_fld_5624
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc'.T := sc'.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc'.T := by linarith
  have h_log_height_hyp_12 : Real.log sc'.T ≤ Θ := by
    have hε0 : 0 < ε := h_step_hyp_45532.ε_pos
    have prop_fld_734 : ε ≤ 1 / 10 := h_step_hyp_45532.card_le_lem_534
    have h_dvd_hyp_98 : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ (8 / ε) ^ r := one_le_pow₀ h_dvd_hyp_98
    have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by rw [← hT]; linarith) (by omega)
    have hN := h_step_hyp_45532.convex_measure_le_lem_1188
    push_cast at hN
    have h_le_hyp_10528 : sc'.T ≤ (N : ℝ) := by
      rw [hT]
      have : sc.T ^ c ≤ (8 / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by rw [← hT] at *; positivity) hp
      linarith
    exact (Real.log_le_log val_fld_2864 h_le_hyp_10528).trans h_step_hyp_45532.log_le_fld_50
  set h_step_hyp_57656 : ℝ := max IsMatrixLinearNePred4 1 with h_abs_hyp_104
  have h1 : 1 ≤ h_step_hyp_57656 := le_max_right _ _
  have hR' : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ h_step_hyp_57656 := fun x α => (h_abs_hyp_42 x α).trans (le_max_left _ _)
  have h_log_hyp_218 : Real.log h_step_hyp_57656 ≤ Θ ^ 2 := by
    rcases le_total IsMatrixLinearNePred4 1 with h | h
    · rw [h_abs_hyp_104, max_eq_right h, Real.log_one]; positivity
    · rw [h_abs_hyp_104, max_eq_left h]; exact h_step_hyp_37910
  set σ : ℝ := 2 * Θ ^ 2 with h_step_hyp_62168
  have hσ : 1 ≤ σ := by nlinarith
  have h_lt_hyp_2044 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_hyp_57656) ≤ σ ^ 2 := by
    have h_log_le_hyp_540 : Real.log (3 * h_step_hyp_57656) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * h_step_hyp_57656) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_hyp_57656) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 h_log_le_hyp_540 h_ne_zero_hyp_608 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have matrix_linear_eq_lem_9940 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul f1 f2 (by positivity) (by positivity)
    have matrix_linear_eq_lem_662 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_step_hyp_62168]; ring
    linarith
  have he0 : 0 < ConvexMeasureNs1482.tendstoDef sc' 2 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have he1 : ConvexMeasureNs1482.tendstoDef sc' 2 ≤ 1 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_log_le_hyp_534 : Real.log (ConvexMeasureNs1482.tendstoDef sc' 2) = -((1 / 3 : ℝ) ^ 2) * Real.log sc'.T := by
    unfold ConvexMeasureNs1482.tendstoDef; rw [Real.log_rpow val_fld_2864]
  set δ : ℝ := ConvexMeasureNs1482.tendstoDef sc' 2 / (4 * m) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_hyp_59250, div_le_one (by positivity)]; nlinarith
  have h := convex_measure_prop_of_log_inj_lem_6 (w := w) hinj h1 hR' v (mvpolyPolyDef_574 v) hσ h_lt_hyp_2044 hδ hδ₁
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  have h_le_hyp_15326 : (0 : ℝ) ≤ ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) := (mvpolyPolyDef_574 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + (1 / 9) * Real.log sc'.T := by
    have : σ / δ = σ * (4 * m) / ConvexMeasureNs1482.tendstoDef sc' 2 := by rw [h_step_hyp_59250]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), h_log_le_hyp_534]
    ring
  have h_step_hyp_22640 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_lt_hyp_74 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_le_hyp_160 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_log_le_hyp_830 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc'.T := Real.log_nonneg (by linarith)
  have h_ne_zero_hyp_1368 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [h_step_hyp_62168] at h_step_hyp_22640; nlinarith
  have hrange : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have linear_recurrence_eq_lem_486 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have linear_recurrence_eq_lem_500 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul h_le_hyp_6188 linear_recurrence_eq_lem_486 (by positivity) (by positivity)
    have linear_recurrence_eq_lem_320 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul h_step_hyp_22396 linear_recurrence_eq_lem_500 (by positivity) (by norm_num)
    have linear_recurrence_eq_lem_844 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [h_step_hyp_62168]; ring
    have linear_recurrence_eq_lem_372 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have core_arithmetic_le_of_matrix_zmod_lem : Θ ^ 8 ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hϖ]; linarith
    linarith
  have h_sum_hyp_8 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * δ) ≤ ConvexMeasureNs1482.tendstoDef sc' 2 := by
    have : (m : ℝ) * δ = ConvexMeasureNs1482.tendstoDef sc' 2 / 4 := by rw [h_step_hyp_59250]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, ConvexMeasureExactNs.mono hu hrange, hd.trans h_sum_hyp_8⟩

end ArtinDedekindLSeries.Below
