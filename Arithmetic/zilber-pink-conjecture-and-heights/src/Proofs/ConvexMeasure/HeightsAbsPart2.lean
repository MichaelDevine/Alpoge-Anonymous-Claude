module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart12
import Proofs.ConvexMeasure.ConvexMeasureNs662TendstoLe22Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ] {𝔭 : CoreArithmeticNs226}

theorem Top.IsAbsPropPred {W : ConvexMeasureNs1562 R} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ tensorLiouvilleDef_126 w Θ) (x : W.X) : W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + tensorLiouvilleDef_126 x Θ := by
  set p := W.ν 𝔭 (w ⊞ Θ)
  have hcol : ∀ y y', (W.convexMeasureDef_398 𝔭 y p - W.D y) + (W.convexMeasureDef_398 𝔭 y' p - W.D y') ≤
      W.convexMeasureDef_398 𝔭 (y ⊞ y') p - W.D (y ⊞ y') := by
    intro y y'
    have := W.col (fun _ : Unit => 𝔭) (fun _ => p) y y' (fun _ => h_step_hyp_14842)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    simp only [Finset.univ_unique, Finset.sum_singleton, hd, one_mul] at this
    linarith
  have polynomial_rings_eq_lem_496 : ∀ q, W.convexMeasureDef_398 𝔭 0 q = 0 := fun q => by
    simpa [ConvexMeasureNs1358.zero_smul'] using W.convex_measure_eq_lem_1024 𝔭 0 x q h_step_hyp_14842
  have mvpoly_poly_ideal_exists_lem_42 : ∀ y, W.convexMeasureDef_398 𝔭 y p - W.D y ≤ norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem Θ := by
    intro y
    have hl := W.core_arithmetic_le_lem_1526 𝔭 y 0 p (W.ν 𝔭 w) h_step_hyp_14842
    rw [polynomial_rings_eq_lem_496, polynomial_rings_eq_lem_496, sub_zero, sub_zero] at hl
    have h_eq_hyp_6708 : dist p (W.ν 𝔭 w) ≤ norm_integral_eq_of_measurable_lem Θ :=
      (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (by rw [dist_comm]; exact ConvexMeasureNs1358.convex_measure_le_lem_4016 w Θ)
    have := hw y
    nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_6708 (dist_nonneg : 0 ≤ dist y 0)]
  have hΘ : norm_integral_eq_of_measurable_lem Θ ^ 2 ≤ W.convexMeasureDef_398 𝔭 Θ p - W.D Θ := by
    rw [hD, sub_zero, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
    refine le_trans ?_ (W.core_arithmetic_le_lem_6208 𝔭 Θ _ h_step_hyp_14842)
    have := ConvexMeasureNs1358.prop_fld_1086 Θ w Θ
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_500 Θ w] at this
    linarith
  refine ConvexMeasureNs662.tendsto_le_lem_22 (norm_integral_eq_of_measurable_lem x ^ 2 / 2) fun ς h_le_hyp_12106 _ => ?_
  have h1 := hcol Θ (ς • x)
  simp only [W.convex_measure_eq_lem_1024 𝔭 ς x p h_step_hyp_14842, W.convex_measure_eq_lem_1554] at h1
  have h2 := mvpoly_poly_ideal_exists_lem_42 (Θ ⊞ ς • x)
  have hn2 : norm_integral_eq_of_measurable_lem (Θ ⊞ ς • x) ^ 2 = norm_integral_eq_of_measurable_lem Θ ^ 2 + ς ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 + 2 * ς * tensorLiouvilleDef_126 x Θ := by
    simp only [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.prop_fld_1570, ConvexMeasureNs1358.convex_measure_le_lem_1476, ConvexMeasureNs1358.convex_measure_eq_lem_5838,
      ConvexMeasureNs1358.convex_measure_eq_lem_500 Θ x]
    ring
  have h_le_hyp_12654 : norm_integral_eq_of_measurable_lem (Θ ⊞ ς • x) * norm_integral_eq_of_measurable_lem Θ ≤ (norm_integral_eq_of_measurable_lem (Θ ⊞ ς • x) ^ 2 + norm_integral_eq_of_measurable_lem Θ ^ 2) / 2 := by
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (Θ ⊞ ς • x) - norm_integral_eq_of_measurable_lem Θ)]
  have hm : (ς : ℝ) * (W.convexMeasureDef_398 𝔭 x p - W.D x) ≤ ς * (tensorLiouvilleDef_126 x Θ + ς * (norm_integral_eq_of_measurable_lem x ^ 2 / 2)) := by nlinarith
  have := le_of_mul_le_mul_left hm (NNReal.coe_pos.2 h_le_hyp_12106)
  linarith

private theorem convex_measure_eq_lem_1560 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z)
    (hc : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * norm_integral_eq_of_measurable_lem (W.K Z b) := by
  have ht : a + t • b = (a + s • b) + (t - s) • b := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hst]
  have hx := W.convex_measure_eq_lem_4970 h (a + s • b) ((t - s) • b)
  rw [W.convex_measure_eq_lem_2714 h, ← ht] at hx
  have hm : ∀ c, W.K Z c ∈ Set.range (W.K Z) := fun c => ⟨c, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans ?_
    rw [hx, ← NNReal.coe_sub hst, ← ConvexMeasureNs1358.convex_measure_eq_lem_6884]
    exact ConvexMeasureNs1358.convex_measure_le_lem_4016 _ _
  ·
    have polynomial_rings_eq_lem_496 : ∀ p, W.convexMeasureDef_398 𝔭 0 p = 0 := fun p => by
      simpa [ConvexMeasureNs1358.zero_smul'] using W.convex_measure_eq_lem_1024 𝔭 0 (W.K Z b) p h_step_hyp_14842
    have hl := W.core_arithmetic_le_lem_1526 𝔭 (W.K Z b) 0 (W.ν 𝔭 (W.K Z (a + t • b))) (W.ν 𝔭 (W.K Z (a + s • b))) h_step_hyp_14842
    have c1 := hc _ (hm (a + t • b)) _ (hm b)
    have c2 := hc _ (hm (a + s • b)) _ (hm b)
    simp only [ConvexMeasureNs1562.diff_deriv_eq_lem, sub_eq_zero] at c1 c2
    rw [polynomial_rings_eq_lem_496, polynomial_rings_eq_lem_496, c1, c2, sub_zero, sub_zero] at hl
    have hip : tensorLiouvilleDef_126 (W.K Z (a + t • b)) (W.K Z b) - tensorLiouvilleDef_126 (W.K Z (a + s • b)) (W.K Z b) =
        (t - s) * norm_integral_eq_of_measurable_lem (W.K Z b) ^ 2 := by
      rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ht]
      simp only [W.convex_measure_prop_of_sum_lem_8 h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub hst, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hd : dist (W.K Z b) 0 = norm_integral_eq_of_measurable_lem (W.K Z b) := rfl
    rw [hip, hd, dist_comm (W.ν 𝔭 _)] at hl
    rcases (dist_nonneg : 0 ≤ dist (W.K Z b) 0).eq_or_lt with h0 | h0
    · rw [hd] at h0; rw [← h0, mul_zero]; exact dist_nonneg
    · rw [sq, ← mul_assoc] at hl
      exact le_of_mul_le_mul_right (by linarith) h0

theorem convex_measure_prop_lem_492 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z)
    (hc : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) (a b) :
    W.ConvexMeasureNs108 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  let γ : ℝ≥0 → W.B 𝔭 := fun u => W.ν 𝔭 (W.K Z (a + u • b))
  have h0 : γ 0 = W.ν 𝔭 (W.K Z a) := by simp [γ]
  have h1 : γ 1 = W.ν 𝔭 (W.K Z a ⊞ W.K Z b) := by simp [γ, W.convex_measure_eq_lem_4970 h]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ T : ℝ≥0, tensorLiouvilleDef_126 x (W.K Z a) + T * tensorLiouvilleDef_126 x (W.K Z b) ≤ W.convexMeasureDef_398 𝔭 x (γ T) := fun T => by
    refine le_trans ?_ (W.core_arithmetic_le_lem_6208 𝔭 x _ h_step_hyp_14842)
    rw [W.convex_measure_eq_lem_4970 h, W.convex_measure_eq_lem_2714 h, ← ConvexMeasureNs1358.convex_measure_eq_lem_5838]
    exact ConvexMeasureNs1358.prop_fld_1086 _ _ _
  have key : W.convexMeasureDef_398 𝔭 x (γ 0) + tensorLiouvilleDef_126 x (W.K Z b) ≤ W.convexMeasureDef_398 𝔭 x (γ 1) := by
    refine ConvexMeasureNs662.tendsto_le_lem_22 (W.convexMeasureDef_398 𝔭 x (γ 0) - tensorLiouvilleDef_126 x (W.K Z a)) fun ε hε prop_fld_734 => ?_
    have he : (ε : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_inv]; exact mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hε.ne')
    have val_fld_5822 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε).2 prop_fld_734
    have h_mem_hyp_1632 : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast prop_fld_734⟩
    have hg : γ 1 = CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (γ 0) (γ ε⁻¹) ε := by
      refine CoreArithmeticNs176.convex_measure_eq_lem_4812 h_mem_hyp_1632 ?_ ?_
      · show dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) ≤
          ε * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.convex_measure_eq_lem_1560 h_step_hyp_14842 h hc a b zero_le_one,
          W.convex_measure_eq_lem_1560 h_step_hyp_14842 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_mul]
        rw [← mul_assoc, he, one_mul]
      · show dist (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ≤
          (1 - ε) * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.convex_measure_eq_lem_1560 h_step_hyp_14842 h hc a b val_fld_5822, W.convex_measure_eq_lem_1560 h_step_hyp_14842 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
        exact le_of_eq (by linear_combination (norm_integral_eq_of_measurable_lem (W.K Z b)) * he)
    have h_exp_le_hyp_16 := W.abs_le_lem_368 𝔭 x h_step_hyp_14842 (γ 0) (γ ε⁻¹) ε h_mem_hyp_1632
    rw [← hg] at h_exp_le_hyp_16
    have hm := mul_le_mul_of_nonneg_left (polynomial_rings_le_of_mvpoly_poly_lem_152 ε⁻¹) (NNReal.coe_nonneg ε)
    rw [mul_add, ← mul_assoc, he, one_mul] at hm
    have ha := W.core_arithmetic_le_lem_6208 𝔭 x (W.K Z a) h_step_hyp_14842
    linarith
  rwa [h0, h1] at key

end ConvexMeasureNs1562

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {σ : Type} [Fintype σ] {𝔭 : CoreArithmeticNs226}

theorem convex_measure_eq_lem_3438 (hn : 0 < R.n) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.matrix_linear_le_lem_4 (z α)) {w : σ × Fin R.n → ℝ≥0}
    (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = tensorLiouvilleDef_126 (W.K Z w) (W.K Z (convexMeasureDef_292 o t)) := by
  rw [W.sum_eq_lem_1504 hn h, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mass_2, convexMeasureDef_292, artinGaloisDef_1548, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [hj']) (by simp), ← ht α]
  simp only [↓reduceIte]
  rcases le_or_gt (j : ℕ) (o α) with hj | hj
  · rw [min_eq_left hj]; ring
  · rcases hw α j (Fin.lt_def.2 hj) with h0 | h0 <;> simp [h0]

theorem convex_measure_prop_lem_1546 (hn : 0 < R.n) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 𝔭.depth R = 1) {Z : σ → convexMeasureDef_416} {z}
    (h : R.ConvexMeasureNs52 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.matrix_linear_le_lem_4 (z α)) :
    W.toConvexMeasureNs1562.Top 𝔭 (W.K Z (convexMeasureDef_292 o t)) := by
  intro x
  set w := W.K Z (convexMeasureDef_292 o t)
  have h_le_hyp_2874 : W.D w = tensorLiouvilleDef_126 w w := W.convex_measure_eq_lem_3438 hn h o (fun α => (ht α).2) (w := convexMeasureDef_292 o t)
    fun α j hj => Or.inl (by simp [convexMeasureDef_292, artinGaloisDef_1548, ne_of_gt hj])
  have h_step_hyp_50860 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - tensorLiouvilleDef_126 x w) := by
    intro ς
    have hl := W.convex_measure_le_lem_2740 h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have hb := ConvexMeasureNs1358.prop_fld_1086 w w (ς • x)
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_5838, ConvexMeasureNs1358.convex_measure_eq_lem_500 w x, ConvexMeasureNs1358.convex_measure_eq_lem_500 w (w ⊞ ς • x)] at hb
    rw [W.convex_measure_eq_lem_1554, h_le_hyp_2874]
    linarith
  have hcd := W.toConvexMeasureNs1562.sum_le_lem_466 (fun _ : Unit => 𝔭) (fun _ => h_step_hyp_14842)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) w x _ (Filter.Eventually.of_forall h_step_hyp_50860)
    fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hd, one_mul, ConvexMeasureNs1562.diff_deriv_eq_lem] at hcd
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_500 w x] at hcd
  linarith

private theorem convex_measure_le_lem_3844 (hn : 0 < R.n) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (o : Fin R.n)
    {Z Y : convexMeasureDef_416} {z}
    (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.matrix_linear_le_lem_4 z) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    dist (W.ν 𝔭 (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ Z)) (W.ν 𝔭 (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ (Z + (𝔭.sumDef_10 ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := by
  have hz : R.ConvexMeasureNs764 z := IsConvexMeasureExistsPred82.2.1 ()
  have hb' : R.Below Y fun i => Real.exp (ConvexMeasureNs662.IsConvexMeasureEqZeroPred14 R 𝔭 z ρ i) / R.J i :=
    ConvexMeasureNs662.exp_eq_of_tendsto_lem hb (ConvexMeasureNs662.tendsto_eq_lem_120 h_step_hyp_14842 hz ρ) (by nlinarith)
  have hZ' : R.ConvexMeasureNs40 Z (ConvexMeasureNs662.IsConvexMeasureEqZeroPred14 R 𝔭 z 0) := by rwa [ConvexMeasureNs662.tendsto_log_eq_lem_40]
  exact W.toConvexMeasureNs1562.convex_measure_le_of_exp_lem_12 (o := o) h_step_hyp_14842 (W.convex_measure_eq_lem_6154 hn h_step_hyp_14842 hd)
    (ConvexMeasureNs662.IsConvexMeasureLePred18 W hn h_step_hyp_14842 hd hz hρ) hZ' hY hi hb'

private theorem convex_measure_prop_lem_704 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) {r : ℝ≥0}
    (hd : r * (CoreArithmeticNs226.inf u).depth R = 1) (o : Fin R.n) {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z)
    (hZ' : R.ConvexMeasureNs40 (Z + Y) z) {t : ℝ≥0} (h_step_hyp_18114 : t ≤ R.matrix_linear_le_lem_4 z) (log_height_finrank_eq_zero_of_mvpoly_poly_lem : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    dist (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y))) (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := by
  have core_arithmetic_exists_lem_828 : 0 < (CoreArithmeticNs226.inf u).depth R := by
    by_contra hc
    nlinarith [NNReal.coe_nonneg r]
  have matrix_linear_eq_zero_lem_508 : 2 ≤ ⌊r * t⌋₊ := Nat.le_floor (by exact_mod_cast log_height_finrank_eq_zero_of_mvpoly_poly_lem)
  set ρ := ⌊r * t⌋₊ - 2 with hρ
  have h_le_hyp_9262 : (ρ : ℝ) + 2 = ⌊r * t⌋₊ := by rw [hρ, Nat.cast_sub matrix_linear_eq_zero_lem_508]; push_cast; ring
  have hle : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) ≤ r * t := by
    exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ r * t)
  have hlt : (r * t : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
  push_cast at hle
  have h_step_hyp_57970 : ∀ X, R.ConvexMeasureNs40 X z → dist (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t X))
      (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ X)) ≤ 3 * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := by
    intro X hX
    have e1 := W.toConvexMeasureNs1562.convex_measure_eq_lem_5432 (o := o) hX (r * t) 1
    have e2 := W.toConvexMeasureNs1562.convex_measure_eq_lem_5432 (o := o) hX ρ 1
    rw [mul_one] at e1 e2
    refine (W.prop_fld_1490 _ _ _ hu).trans ?_
    rw [← W.toConvexMeasureNs1562.convex_measure_eq_lem_5432 hX r t, e1, e2, ConvexMeasureNs1358.abs_le_lem_2030]
    have hn1 := W.toConvexMeasureNs1562.convex_measure_le_lem_2914 (o := o) hX 1
    rw [NNReal.coe_one, one_mul] at hn1
    have habs : |((r * t : ℝ≥0) : ℝ) - ((ρ : ℝ≥0) : ℝ)| ≤ 3 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    exact mul_le_mul habs hn1 (dist_nonneg) (by norm_num)
  have hmid := W.convex_measure_le_lem_3844 hn hu core_arithmetic_exists_lem_828 o IsConvexMeasureExistsPred82 (ρ := ρ) ?_ hY hi hb
  · simp only [CoreArithmeticNs226.sumDef_10, one_pow, one_smul] at hmid
    calc _ ≤ dist (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y)))
            (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ (Z + Y)))
          + dist (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ (Z + Y))) (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ Z))
          + dist (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ Z)) (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 3 * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 + 4 * (o : ℕ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 + 3 * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := by
          refine add_le_add (add_le_add (h_step_hyp_57970 _ hZ') ?_) ?_
          · rw [dist_comm]; exact hmid
          · rw [dist_comm]; exact h_step_hyp_57970 _ IsConvexMeasureExistsPred82
      _ = _ := by ring
  · have e : (r : ℝ) * t * (CoreArithmeticNs226.inf u).depth R = t := by rw [mul_right_comm, hd, one_mul]
    have := mul_le_mul_of_nonneg_right (show (ρ : ℝ) + 1      ≤ r * t - 1 by linarith) core_arithmetic_exists_lem_828.le
    nlinarith

theorem convex_measure_prop_lem_1784 (hn : 0 < R.n) (hs : W.toConvexMeasureNs1562.CoreArithmeticNs3364) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R)
    (hd : (CoreArithmeticNs226.inf u).depth R = 1) (o : Fin R.n) {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z)
    {t : ℝ≥0} (ht : 0 < t)
    (h_step_hyp_18114 : t ≤ R.matrix_linear_le_lem_4 z) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y)) = W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z) := by
  have hZ' : R.ConvexMeasureNs40 (Z + Y) z :=
    ConvexMeasureNs662.convex_measure_prop_lem_1226 IsConvexMeasureExistsPred82 (lt_of_lt_of_le (NNReal.coe_pos.2 ht) h_step_hyp_18114) hY hi hb
  set A := W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y)
  set B := W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z
  have hAB : norm_integral_eq_of_measurable_lem A ^ 2 = norm_integral_eq_of_measurable_lem B ^ 2 := by
    rw [W.toConvexMeasureNs1562.convex_measure_le_lem_1074 hZ' t, W.toConvexMeasureNs1562.convex_measure_le_lem_1074 IsConvexMeasureExistsPred82 t]
  have polynomial_rings_eq_lem_496 : ∀ 𝔮 p, 𝔮.ConvexMeasureSitesNs2 R → W.convexMeasureDef_398 𝔮 0 p = 0 := fun 𝔮 p h_eq_hyp_8458 => by
    simpa [ConvexMeasureNs1358.zero_smul'] using W.convex_measure_eq_lem_1024 𝔮 0 B p h_eq_hyp_8458
  have key : dist (W.ν (.inf u) A) (W.ν (.inf u) B) ^ 2 ≤ 0 := by
    refine ConvexMeasureNs662.tendsto_le_lem_22 (norm_integral_eq_of_measurable_lem B * ((4 * (o : ℕ) + 6) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38) * t)
      fun ε hε prop_fld_734 => ?_
    have h_eq_hyp_2690 : 0 < t * ε := mul_pos ht hε
    set r : ℝ≥0 := 2 / (t * ε) with hr
    have hr0 : 0 < r := div_pos two_pos h_eq_hyp_2690
    have h_eq_hyp_2206 : (r : ℝ) * (t * ε) = 2 := by
      rw [hr, NNReal.coe_div]; push_cast; field_simp
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_6104⟩ := ConvexMeasureNs662.convex_measure_exists_lem_48 (R := R) (s := 1 / (r : ℝ)) (by positivity)
    have hrd : (r : ℝ) * (CoreArithmeticNs226.inf v).depth R = 1 := by rw [h_eq_hyp_6104]; field_simp
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : 2 ≤ r * t := by
      have : (2 : ℝ) ≤ r * t := by nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg ε]
      exact_mod_cast this
    have mvpoly_poly_supp_mem_lem_114 := W.convex_measure_prop_lem_704 hn core_arithmetic_eq_lem_15176 hrd o IsConvexMeasureExistsPred82 hZ' h_step_hyp_18114 log_height_finrank_eq_zero_of_mvpoly_poly_lem hY hi hb
    have hS : ∀ x w, W.convexMeasureDef_398 (.inf u) x (W.ν (.inf u) w) =
        (1 / (r : ℝ)) * W.convexMeasureDef_398 (.inf v) x (W.ν (.inf v) (r • w)) := by
      intro x w
      have := hs u v 1 r x w hu core_arithmetic_eq_lem_15176 (by rw [hd, h_eq_hyp_6104, NNReal.coe_one]; field_simp)
      rwa [hd, one_mul, one_smul, h_eq_hyp_6104] at this
    have hlip := W.core_arithmetic_le_lem_1526 (.inf v) B 0 (W.ν (.inf v) (r • B)) (W.ν (.inf v) (r • A)) core_arithmetic_eq_lem_15176
    rw [polynomial_rings_eq_lem_496 _ _ core_arithmetic_eq_lem_15176, polynomial_rings_eq_lem_496 _ _ core_arithmetic_eq_lem_15176, sub_zero, sub_zero, dist_comm (W.ν _ (r • B))] at hlip
    have hq : (1 / (r : ℝ)) * (W.convexMeasureDef_398 (.inf v) B (W.ν (.inf v) (r • B)) -
        W.convexMeasureDef_398 (.inf v) B (W.ν (.inf v) (r • A))) ≤
        (1 / (r : ℝ)) * (norm_integral_eq_of_measurable_lem B * ((4 * (o : ℕ) + 6) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left mvpoly_poly_supp_mem_lem_114 dist_nonneg))
        (by positivity)
    have hsq := W.prop_fld_1284 (.inf u) B (W.ν (.inf u) A) hu
    rw [W.prop_fld_1890 _ _ hu, hS B A] at hsq
    have h_nat_deg_eq_hyp_30 := W.core_arithmetic_le_lem_6208 (.inf u) B B hu
    rw [hS B B, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem] at h_nat_deg_eq_hyp_30
    have h_scheme_hyp_16 : 2 * (1 / (r : ℝ)) = t * ε := by
      field_simp; linarith [h_eq_hyp_2206]
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := W.ν (.inf u) A) (y := W.ν (.inf u) B)])

theorem convex_measure_eq_lem_628 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R) {o : Fin R.n}
    (ho : (o : ℕ) = 0) {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) (hz : 2 * (CoreArithmeticNs226.fin u).depth R < R.matrix_linear_le_lem_4 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    W.ν (.fin u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o 1 (Z + IsAbelianHeightsLePred24 u • Y)) = W.ν (.fin u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o 1 Z) := by
  have hdist := W.convex_measure_le_lem_3844 (Fin.pos o) hu hd o IsConvexMeasureExistsPred82 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Nat.cast_zero, mul_zero, zero_mul] at hdist
  simp only [Nat.cast_one, pow_one, CoreArithmeticNs226.sumDef_10] at hdist
  exact (dist_le_zero.1 hdist).symm

end ConvexMeasureNs908
end PlacedTensorLiouville.Heights
