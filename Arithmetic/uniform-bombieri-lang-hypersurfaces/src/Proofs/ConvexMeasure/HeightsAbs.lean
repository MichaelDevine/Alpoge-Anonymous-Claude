module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs662TendstoLe22

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ] {𝔭 : CoreArithmeticNs226}

theorem Top.IsAbsPropPred {W : ConvexMeasureNs1562 R} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ tensorLiouvilleDef_126 w Θ) (x : W.X) : W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + tensorLiouvilleDef_126 x Θ := by
  have upper : ∀ y, W.convexMeasureDef_398 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem Θ := fun y => by
    have sum_ne_zero_of_abs_lem : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ norm_integral_eq_of_measurable_lem Θ := by
      rw [dist_comm]
      exact (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (ConvexMeasureNs1358.convex_measure_le_lem_4016 w Θ)
    linarith [W.convex_measure_le_lem_464 h_step_hyp_14842 y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem y)]
  have lower : norm_integral_eq_of_measurable_lem Θ ^ 2 ≤ W.convexMeasureDef_398 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem Θ, ConvexMeasureNs1358.prop_fld_1086 Θ w Θ, W.core_arithmetic_le_lem_6208 𝔭 Θ (w ⊞ Θ) h_step_hyp_14842, ConvexMeasureNs1358.convex_measure_eq_lem_500 w Θ]
  refine ConvexMeasureNs662.tendsto_le_lem_22 (norm_integral_eq_of_measurable_lem x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => h_step_hyp_14842) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.convex_measure_eq_lem_1554, W.convex_measure_eq_lem_1024 𝔭 ς x _ h_step_hyp_14842] at col
  have box : norm_integral_eq_of_measurable_lem (Θ ⊞ ς • x) ^ 2 = norm_integral_eq_of_measurable_lem Θ ^ 2 + ς ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 + 2 * (ς * tensorLiouvilleDef_126 x Θ) := by
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.prop_fld_1570, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.convex_measure_eq_lem_6884, ConvexMeasureNs1358.convex_measure_eq_lem_5838,
      mul_pow, ConvexMeasureNs1358.convex_measure_eq_lem_500]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (norm_integral_eq_of_measurable_lem (Θ ⊞ ς • x) - norm_integral_eq_of_measurable_lem Θ)]

private theorem convex_measure_eq_lem_1560 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (hc : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * norm_integral_eq_of_measurable_lem (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * norm_integral_eq_of_measurable_lem (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.convex_measure_eq_lem_5096 h_step_hyp_14842 hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.convex_measure_prop_of_sum_lem_40 h, W.convex_measure_prop_of_sum_lem_8 h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem convex_measure_prop_lem_492 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (hc : W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))) (a b) :
    W.ConvexMeasureNs108 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine ConvexMeasureNs662.tendsto_le_lem_22 (W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (W.K Z a)) - tensorLiouvilleDef_126 x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have matrix_linear_mem_lem_64 := W.convex_measure_eq_lem_1560 h_step_hyp_14842 h hc a b (zero_le (a := ε⁻¹))
  have first := W.convex_measure_eq_lem_1560 h_step_hyp_14842 h hc a b zero_le_one
  have second := W.convex_measure_eq_lem_1560 h_step_hyp_14842 h hc a b ((one_le_inv₀ pos).2 le)
  have polynomial_rings_eq_lem_2166 := CoreArithmeticNs176.convex_measure_eq_lem_4812 mem (first.trans (by rw [matrix_linear_mem_lem_64]; push_cast; field_simp; ring)).le
    (second.trans (by rw [matrix_linear_mem_lem_64]; push_cast; field_simp; ring)).le
  have val_fld_226 := W.abs_le_lem_368 𝔭 x h_step_hyp_14842 (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← polynomial_rings_eq_lem_2166, zero_smul, add_zero, one_smul, W.convex_measure_eq_lem_4970 h a b] at val_fld_226
  have log_eventually_lem_8 : tensorLiouvilleDef_126 x (W.K Z a) + (ε : ℝ)⁻¹ * tensorLiouvilleDef_126 x (W.K Z b) ≤ W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.core_arithmetic_le_lem_6208 𝔭 x _ h_step_hyp_14842)
    rw [W.convex_measure_eq_lem_4970 h, W.convex_measure_eq_lem_2714 h, ← NNReal.coe_inv, ← ConvexMeasureNs1358.convex_measure_eq_lem_5838]
    exact ConvexMeasureNs1358.prop_fld_1086 _ _ _
  have h_mvpoly_poly_mem_hyp_16 := mul_le_mul_of_nonneg_left log_eventually_lem_8 ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at h_mvpoly_poly_mem_hyp_16
  linarith

end ConvexMeasureNs1562

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {σ : Type} [Fintype σ] {𝔭 : CoreArithmeticNs226}

theorem convex_measure_eq_lem_3438 (hn : 0 < R.n) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.matrix_linear_le_lem_4 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = tensorLiouvilleDef_126 (W.K Z w) (W.K Z (convexMeasureDef_292 o t)) := by
  rw [W.sum_eq_lem_1504 hn h, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 (.convex_measure_eq_lem_6540 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mass_2, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [convexMeasureDef_292, artinGaloisDef_1548, hj']) (by simp)]
  simp only [convexMeasureDef_292, artinGaloisDef_1548, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem convex_measure_prop_lem_1546 (hn : 0 < R.n) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 𝔭.depth R = 1) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.matrix_linear_le_lem_4 (z α)) :
    W.toConvexMeasureNs1562.Top 𝔭 (W.K Z (convexMeasureDef_292 o t)) := by
  intro x
  have height := W.convex_measure_eq_lem_3438 hn h o (fun α => (ht α).2) (w := convexMeasureDef_292 o t) fun α j hj => by simp [convexMeasureDef_292, artinGaloisDef_1548, hj.ne']
  set w := W.K Z (convexMeasureDef_292 o t) with hw
  have defect : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - tensorLiouvilleDef_126 x w) := fun ς => by
    have low := W.convex_measure_le_lem_2740 h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := ConvexMeasureNs1358.prop_fld_1086 w w (ς • x)
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_5838, ConvexMeasureNs1358.convex_measure_eq_lem_500 w x, ConvexMeasureNs1358.convex_measure_eq_lem_500 w (w ⊞ ς • x)] at add
    rw [W.convex_measure_eq_lem_1554, height]
    linarith
  have bound := W.toConvexMeasureNs1562.sum_le_lem_466 (fun _ : Unit => 𝔭) (fun _ => h_step_hyp_14842) Subsingleton.pairwise w x _
    (Eventually.of_forall defect) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, ConvexMeasureNs1562.diff_deriv_eq_lem, ConvexMeasureNs1358.convex_measure_eq_lem_500 w x] at bound
  linarith

private theorem convex_measure_le_lem_3844 (hn : 0 < R.n) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : convexMeasureDef_416} {z}
    (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.matrix_linear_le_lem_4 z) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    dist (W.ν 𝔭 (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ Z)) (W.ν 𝔭 (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ (Z + (𝔭.sumDef_10 ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 :=
  W.toConvexMeasureNs1562.convex_measure_le_of_exp_lem_12 h_step_hyp_14842 (W.convex_measure_eq_lem_6154 hn h_step_hyp_14842 hd) (ConvexMeasureNs662.IsConvexMeasureLePred18 W hn h_step_hyp_14842 hd (IsConvexMeasureExistsPred82.2.1 ()) hρ) (ConvexMeasureNs662.tendsto_log_eq_lem_40.symm ▸ IsConvexMeasureExistsPred82) hY hi
    (ConvexMeasureNs662.exp_eq_of_tendsto_lem hb (ConvexMeasureNs662.tendsto_eq_lem_120 h_step_hyp_14842 (IsConvexMeasureExistsPred82.2.1 ()) ρ) (by linarith))

private theorem convex_measure_prop_lem_704 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) {r : ℝ≥0}
    (hd : r * (CoreArithmeticNs226.inf u).depth R = 1) (o : Fin R.n) {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z)
    (hZ' : R.ConvexMeasureNs40 (Z + Y) z) {t : ℝ≥0} (h_step_hyp_18114 : t ≤ R.matrix_linear_le_lem_4 z) (log_height_finrank_eq_zero_of_mvpoly_poly_lem : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    dist (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y))) (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast log_height_finrank_eq_zero_of_mvpoly_poly_lem))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (CoreArithmeticNs226.inf u).depth R < R.matrix_linear_le_lem_4 z := by
    calc (ρ + 1) * (CoreArithmeticNs226.inf u).depth R < r * t * (CoreArithmeticNs226.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.matrix_linear_le_lem_4 z := h_step_hyp_18114
  have step := W.convex_measure_le_lem_3844 hn hu pos o IsConvexMeasureExistsPred82 depth hY hi hb
  rw [CoreArithmeticNs226.sumDef_10, one_pow, one_smul] at step
  have sum_ne_zero_of_abs_lem : ∀ {X}, R.ConvexMeasureNs40 X z → dist (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t X))
      (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ X)) ≤ 3 * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 := fun {X} hX => by
    refine (W.prop_fld_1490 _ _ _ hu).trans ?_
    rw [← W.toConvexMeasureNs1562.convex_measure_eq_lem_5432 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toConvexMeasureNs1562.convex_measure_eq_lem_5432 hX,
      W.toConvexMeasureNs1562.convex_measure_eq_lem_5432 hX ρ, ConvexMeasureNs1358.abs_le_lem_2030]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toConvexMeasureNs1562.convex_measure_le_lem_2914 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y)))
    (W.ν (.inf u) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z)) (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ (Z + Y)))
    (W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o ρ Z))
  rw [dist_comm] at step
  linarith [sum_ne_zero_of_abs_lem IsConvexMeasureExistsPred82, sum_ne_zero_of_abs_lem hZ']

theorem convex_measure_prop_lem_1784 (hn : 0 < R.n) (hs : W.toConvexMeasureNs1562.CoreArithmeticNs3364) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R)
    (hd : (CoreArithmeticNs226.inf u).depth R = 1) (o : Fin R.n) {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) {t : ℝ≥0} (ht : 0 < t)
    (h_step_hyp_18114 : t ≤ R.matrix_linear_le_lem_4 z) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y)) = W.ν (.inf u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := ConvexMeasureNs662.convex_measure_prop_lem_1226 IsConvexMeasureExistsPred82 (ht'.trans_le h_step_hyp_18114) hY hi hb
  have norm : norm_integral_eq_of_measurable_lem (W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y)) = norm_integral_eq_of_measurable_lem (W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toConvexMeasureNs1562.convex_measure_le_lem_1074 hZ', W.toConvexMeasureNs1562.convex_measure_le_lem_1074 IsConvexMeasureExistsPred82]
  refine W.toConvexMeasureNs1562.convex_measure_eq_lem_1870 hu norm ?_
  rw [← norm]
  set x := W.toConvexMeasureNs1562.convexMeasureDef_824 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 with hC
  refine ConvexMeasureNs662.tendsto_le_lem_22 (t / 2 * (norm_integral_eq_of_measurable_lem x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, core_arithmetic_eq_lem_15176, val_iff_lem_160⟩ := ConvexMeasureNs662.convex_measure_exists_lem_48 (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (CoreArithmeticNs226.inf v).depth R = 1 := by
    rw [val_iff_lem_160, hr]
    push_cast
    field_simp
  have abs_le_lem_2164 : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have sum_ne_zero_of_abs_lem := W.convex_measure_prop_lem_704 hn core_arithmetic_eq_lem_15176 inv o IsConvexMeasureExistsPred82 hZ' h_step_hyp_18114 abs_le_lem_2164 hY hi hb
  have IsSumZmodLePred8 := W.toConvexMeasureNs1562.convex_measure_le_lem_464 core_arithmetic_eq_lem_15176 x (W.ν _ (r • x)) (W.ν _ (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z))
  rw [W.toConvexMeasureNs1562.convex_measure_le_lem_1556 core_arithmetic_eq_lem_15176] at IsSumZmodLePred8
  have low : r * norm_integral_eq_of_measurable_lem x ^ 2 - norm_integral_eq_of_measurable_lem x * C ≤ W.convexMeasureDef_398 _ x (W.ν (.inf v) (r • W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem x)]
  have scale := hs v u r 1 x (W.toConvexMeasureNs1562.convexMeasureDef_824 o t Z) core_arithmetic_eq_lem_15176 hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have coeff_exists_of_mvpoly_poly_lem_32 := mul_le_mul_of_nonneg_left low (core_arithmetic_eq_lem_15176.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, val_iff_lem_160] at coeff_exists_of_mvpoly_poly_lem_32
  linarith

theorem convex_measure_eq_lem_628 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) (hz : 2 * (CoreArithmeticNs226.fin u).depth R < R.matrix_linear_le_lem_4 z) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) :
    W.ν (.fin u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o 1 (Z + IsAbelianHeightsLePred24 u • Y)) = W.ν (.fin u) (W.toConvexMeasureNs1562.convexMeasureDef_824 o 1 Z) := by
  have step := W.convex_measure_le_lem_3844 o.pos hu hd o IsConvexMeasureExistsPred82 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, CoreArithmeticNs226.sumDef_10, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end ConvexMeasureNs908
end PlacedTensorLiouville.Heights
