module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2
import Proofs.CoreArithmetic.CombinatoricsGraphNs450WittSubspaceLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)
private theorem convex_measure_le_lem_756 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) : 0 ≤ 𝔭.depth R := h_step_hyp_14842.2.1.tendsto_log_le_lem_10.2
theorem convex_measure_le_lem_2294 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (z x : W.X) : 0 ≤ W.diff_deriv_eq_lem 𝔭 z x := by
  unfold diff_deriv_eq_lem
  linarith [W.core_arithmetic_le_lem_6208 𝔭 z x h_step_hyp_14842, ConvexMeasureNs1358.convex_measure_eq_lem_500 z x]
theorem convex_measure_eq_zero_lem_318 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (g : ProjectiveVarieties) (z x : W.X) :
    W.diff_deriv_eq_lem 𝔭 (g • z) (g • x) = W.diff_deriv_eq_lem 𝔭 z x := by
  simp only [diff_deriv_eq_lem, W.prop_fld_1510 𝔭 g x h_step_hyp_14842, W.prop_fld_1394 𝔭 g z _ h_step_hyp_14842, W.convex_measure_eq_lem_3466]
private theorem convex_measure_eq_zero_lem_246 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (p) : W.convexMeasureDef_398 𝔭 0 p = 0 := by
  simpa [ConvexMeasureNs1358.zero_smul'] using W.convex_measure_eq_lem_1024 𝔭 0 0 p h_step_hyp_14842
theorem convex_measure_le_lem_464 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x : W.X) (p q) :
    W.convexMeasureDef_398 𝔭 x p - W.convexMeasureDef_398 𝔭 x q ≤ norm_integral_eq_of_measurable_lem x * dist p q := by
  have h := W.core_arithmetic_le_lem_1526 𝔭 x 0 p q h_step_hyp_14842
  rw [convex_measure_eq_zero_lem_246 W h_step_hyp_14842, convex_measure_eq_zero_lem_246 W h_step_hyp_14842] at h
  simpa using h
theorem convex_measure_le_lem_2522 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x y : W.X) (p) :
    W.convexMeasureDef_398 𝔭 x p - W.convexMeasureDef_398 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  have h := W.core_arithmetic_le_lem_1526 𝔭 x y p (W.ν 𝔭 0) h_step_hyp_14842
  rw [W.core_arithmetic_eq_zero_lem_512 𝔭 x h_step_hyp_14842, W.core_arithmetic_eq_zero_lem_512 𝔭 y h_step_hyp_14842] at h
  linarith
theorem convex_measure_eq_of_cont_lem_12 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) :
    Continuous fun q : W.X × W.B 𝔭 => W.convexMeasureDef_398 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun q : W.X × W.B 𝔭 =>
    dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + norm_integral_eq_of_measurable_lem q₀.1 * dist q.2 q₀.2) (fun q => ?_) ?_
  · have a := convex_measure_le_lem_2522 W h_step_hyp_14842 q₀.1 q.1 q.2
    have b := convex_measure_le_lem_464 W h_step_hyp_14842 q₀.1 q₀.2 q.2
    rw [dist_comm q₀.1] at a
    rw [dist_comm q₀.2] at b
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [convex_measure_le_lem_2522 W h_step_hyp_14842 q.1 q₀.1 q.2, convex_measure_le_lem_464 W h_step_hyp_14842 q₀.1 q.2 q₀.2]
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + norm_integral_eq_of_measurable_lem q₀.1 * dist q.2 q₀.2).tendsto' q₀ 0 (by simp)
private theorem convex_measure_le_lem_4102 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x z : W.X) :
    W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 z) ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem z := by
  have h := convex_measure_le_lem_464 W h_step_hyp_14842 x (W.ν 𝔭 z) (W.ν 𝔭 0)
  rwa [W.core_arithmetic_eq_zero_lem_512 𝔭 x h_step_hyp_14842, sub_zero, W.prop_fld_1890 𝔭 z h_step_hyp_14842] at h
theorem convex_measure_le_lem_1556 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (t : ℝ≥0) (x : W.X) :
    W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (t • x)) = t * norm_integral_eq_of_measurable_lem x ^ 2 := by
  have up := convex_measure_le_lem_4102 W h_step_hyp_14842 x (t • x)
  have lo := W.core_arithmetic_le_lem_6208 𝔭 x (t • x) h_step_hyp_14842
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_6884] at up
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_5838, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem] at lo
  exact le_antisymm (up.trans_eq (by ring)) lo
theorem convex_measure_eq_lem_1870 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {x z : W.X} (hn : norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem z)
    (h : norm_integral_eq_of_measurable_lem z ^ 2 ≤ W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have key := W.prop_fld_1284 𝔭 x (W.ν 𝔭 z) h_step_hyp_14842
  rw [W.prop_fld_1890 𝔭 z h_step_hyp_14842, hn] at key
  have d0 : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ≤ 0 := by
    nlinarith [dist_nonneg (x := W.ν 𝔭 z) (y := W.ν 𝔭 x)]
  exact (dist_le_zero.1 d0).symm
private theorem abelian_heights_le_lem_270 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.diff_deriv_eq_lem 𝔭 z (t • x) - ς ^ 2 * (t * norm_integral_eq_of_measurable_lem z ^ 2 / 2) ≤ W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (t • x)) +
      W.convexMeasureDef_398 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.convexMeasureDef_398 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have hu : norm_integral_eq_of_measurable_lem (x ⊞ ς • z) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + (ς : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 + 2 * ς * tensorLiouvilleDef_126 x z := by
    simp only [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.prop_fld_1570, ConvexMeasureNs1358.convex_measure_le_lem_1476, ConvexMeasureNs1358.convex_measure_eq_lem_5838]
    ring
  have hb := convex_measure_le_lem_4102 W h_step_hyp_14842 (x ⊞ ς • z) (t • x)
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_6884] at hb
  rw [diff_deriv_eq_lem, ConvexMeasureNs1358.convex_measure_le_lem_1476, convex_measure_le_lem_1556 W h_step_hyp_14842, W.convex_measure_eq_lem_1024 𝔭 ς z _ h_step_hyp_14842]
  nlinarith [mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg (norm_integral_eq_of_measurable_lem (x ⊞ ς • z) - norm_integral_eq_of_measurable_lem x))]
theorem sum_le_lem_466 {ι : Type} [Fintype ι] (𝔭 : ι → CoreArithmeticNs226) (h_step_hyp_14842 : ∀ a, (𝔭 a).ConvexMeasureSitesNs2 R)
    (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d)
    (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.diff_deriv_eq_lem (𝔭 a) z (t a • x) ≤ d := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ a, (𝔭 a).depth R * ((t a : ℝ) * norm_integral_eq_of_measurable_lem z ^ 2 / 2) := ⟨_, rfl⟩
  have lim : Tendsto (fun ς : ℝ≥0 => d + (ς : ℝ) * C) (𝓝[>] 0) (𝓝 d) := by
    have hc := (by fun_prop : Continuous fun ς : ℝ≥0 => d + (ς : ℝ) * C).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_le_hyp_12106 hpos
  have h_lt_hyp_1972 : (0 : ℝ) < ς := NNReal.coe_pos.2 hpos
  have hcol := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_step_hyp_14842 hd
  beta_reduce at hcol
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (abelian_heights_le_lem_270 W (h_step_hyp_14842 a) x z (t a) ς) (convex_measure_le_lem_756 (h_step_hyp_14842 a))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hC,
    mul_left_comm _ (ς : ℝ), mul_left_comm _ ((ς : ℝ) ^ 2), ← Finset.mul_sum] at hsum
  refine le_of_mul_le_mul_left ?_ h_lt_hyp_1972
  nlinarith
theorem convex_measure_eq_lem_5096 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {S : Set W.X} (h : W.CoreArithmeticNs130 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) : dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  simp only [CoreArithmeticNs130, diff_deriv_eq_lem, sub_eq_zero] at h
  have sq : dist x y ^ 2 ≤ dist x y * dist (W.ν 𝔭 x) (W.ν 𝔭 y) := by
    linarith [W.core_arithmetic_le_lem_1526 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_step_hyp_14842, ConvexMeasureNs1358.integral_eq_lem_174 x y, ConvexMeasureNs1358.convex_measure_eq_lem_500 x y,
      h x hx x hx, h x hx y hy, h y hy x hx, h y hy y hy]
  refine le_antisymm (W.prop_fld_1490 𝔭 x y h_step_hyp_14842) ?_
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := W.ν 𝔭 x) (y := W.ν 𝔭 y),
    W.prop_fld_1490 𝔭 x y h_step_hyp_14842]
theorem convex_measure_eq_lem_6610 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {S : Set W.X} (h : W.CoreArithmeticNs130 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = CoreArithmeticNs176.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have g := CoreArithmeticNs176.convex_measure_le_lem_3406 (W.ν 𝔭 x) (W.ν 𝔭 y) (W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [convex_measure_eq_lem_5096 W h_step_hyp_14842 h hm hx, convex_measure_eq_lem_5096 W h_step_hyp_14842 h hm hy,
    convex_measure_eq_lem_5096 W h_step_hyp_14842 h hx hy] at g
  have c1 := ConvexMeasureNs1358.combinatoricsGraphDef_36 x x y
  have c2 := ConvexMeasureNs1358.combinatoricsGraphDef_36 y x y
  rw [dist_self, dist_comm x ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c1
  rw [dist_self, dist_comm y x, dist_comm y ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c2
  apply dist_le_zero.1
  show dist _ (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2)) ≤ 0
  nlinarith [dist_nonneg (x := W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (y := CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2))]
theorem convex_measure_prop_lem_1166 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) :
    W.CoreArithmeticNs130 𝔭 S := by
  intro x hx z hz
  have hs := sum_le_lem_466 W (fun _ : Unit => 𝔭) (fun _ => h_step_hyp_14842)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς]; simp) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hs
  refine le_antisymm ?_ (convex_measure_le_lem_2294 W h_step_hyp_14842 z x)
  nlinarith
private theorem convex_measure_eq_lem_5878 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {S : Set W.X} (h : W.CoreArithmeticNs130 𝔭 S) {ι : Type}
    [Fintype ι] {Γ : ι → ι → ℝ} (c : ConvexMeasureNs994 W.X ι Γ) (hc : Set.range c.comb ⊆ S)
    (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) =
      CoreArithmeticNs176.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have hm : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.convex_measure_eq_of_zmod_lem_578, c.combinatorics_graph_eq_lem_6112]
  rw [hm]
  exact convex_measure_eq_lem_6610 W h_step_hyp_14842 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hm ▸ hc ⟨_, rfl⟩)
theorem convex_measure_prop_lem_632 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.CoreArithmeticNs130 𝔭 S ∧ W.CoreArithmeticNs130 𝔭 S' ∧
      (∀ l, norm_integral_eq_of_measurable_lem (y l) ≤ N) ∧ Pairwise (fun l l' => tensorLiouvilleDef_126 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : ConvexMeasureNs994 W.X _ Γ)
        (c' : ConvexMeasureNs994 W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have key : ∀ j : ℕ, dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e + 2 * √((1 / 2) ^ j * N ^ 2) := by
    intro j
    obtain ⟨y, S, S', hS, hS', hN, h_step_hyp_7524, ⟨Γ, Γ', c, c', hc, hc', hx, hx', hy⟩, h_eq_hyp_3334⟩ :=
      h (2 ^ j)
    have h_eq_hyp_8354 := CombinatoricsGraphNs450.sum_le_lem_632 (f := fun a => W.ν 𝔭 (c.comb a))
      (f' := fun a => W.ν 𝔭 (c'.comb a)) (convex_measure_eq_lem_5878 W h_step_hyp_14842 hS c hc) (convex_measure_eq_lem_5878 W h_step_hyp_14842 hS' c' hc')
      j (fun l => Pi.single none 1 + Pi.single (some l) 1)
      (fun l => Pi.single none 1 + Pi.single (some l) 1) fun l => by
        rw [c.combinatorics_graph_eq_lem_6112, c'.combinatorics_graph_eq_lem_6112, hx, hx', (hy l).1, (hy l).2]
        exact h_eq_hyp_3334 l
    have box {Γ₀} (c₀ : ConvexMeasureNs994 W.X _ Γ₀)
        (e₀ : ∀ l, c₀.comb (Pi.single (some l) 1) = y l) :=
      CombinatoricsGraphNs450.sum_le_lem_1378 c₀ j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
        (fun l => by rw [e₀ l]; exact hN l)
        fun k l artin_galois_exists_lem_838 => by beta_reduce; rw [e₀, e₀]; exact h_step_hyp_7524 artin_galois_exists_lem_838
    have d1 := box c fun l => (hy l).1
    have d2 := box c' fun l => (hy l).2
    beta_reduce at h_eq_hyp_8354 d1 d2
    rw [hx] at d1
    rw [hx'] at d2
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans d1)
      h_eq_hyp_8354) ((dist_comm _ _).trans_le ((W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans d2))).trans_eq (by ring))
  have lim : Tendsto (fun j : ℕ => e + 2 * √((1 / 2 : ℝ) ^ j * N ^ 2)) atTop
      (𝓝 (e + 2 * √(0 * N ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).sqrt))
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim key
theorem convex_measure_le_lem_808 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x' x'' ω : W.X) (h : tensorLiouvilleDef_126 x' ω ≤ tensorLiouvilleDef_126 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * norm_integral_eq_of_measurable_lem ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.diff_deriv_eq_lem 𝔭 ω x' := by
  have hb (y : W.X) : tensorLiouvilleDef_126 y ω + norm_integral_eq_of_measurable_lem ω ^ 2 ≤ W.convexMeasureDef_398 𝔭 ω (W.ν 𝔭 (y ⊞ ω)) := by
    have := ConvexMeasureNs1358.prop_fld_1086 ω y ω
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_500 ω y, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem] at this
    exact this.trans (W.core_arithmetic_le_lem_6208 𝔭 ω _ h_step_hyp_14842)
  have cc := W.abs_le_lem_368 𝔭 ω h_step_hyp_14842 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have lp := convex_measure_le_lem_464 W h_step_hyp_14842 ω (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)) (W.ν 𝔭 x')
  have cn := CoreArithmeticNs176.convex_measure_le_lem_3406 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (W.ν 𝔭 x') (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have e1 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x' ⊞ ω)) ≤ norm_integral_eq_of_measurable_lem ω :=
    (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (ConvexMeasureNs1358.convex_measure_le_lem_4016 x' ω)
  have e2 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x'' ⊞ ω)) ≤ dist (W.ν 𝔭 x') (W.ν 𝔭 x'') + norm_integral_eq_of_measurable_lem ω := by
    linarith [dist_triangle (W.ν 𝔭 x') (W.ν 𝔭 x'') (W.ν 𝔭 (x'' ⊞ ω)),
      (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (ConvexMeasureNs1358.convex_measure_le_lem_4016 x'' ω)]
  set m := CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
  rw [dist_comm m] at lp
  unfold diff_deriv_eq_lem
  linarith [hb x', hb x'', sq_nonneg (norm_integral_eq_of_measurable_lem ω - dist (W.ν 𝔭 x') m),
    pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2,
    mul_nonneg (dist_nonneg (x := W.ν 𝔭 x') (y := W.ν 𝔭 x'')) (dist_nonneg (x := ω) (y := 0)),
    sq_nonneg (dist (W.ν 𝔭 x') (W.ν 𝔭 x''))]
end ConvexMeasureNs1562

end PlacedTensorLiouville.Heights
