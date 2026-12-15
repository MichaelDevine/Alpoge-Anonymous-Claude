module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
import Proofs.ConvexMeasure.HeightsMeasurableEq70
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs450WittSubspaceLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)
private theorem convex_measure_le_lem_756 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) : 0 ≤ 𝔭.depth R := h_step_hyp_14842.2.1.tendsto_log_le_lem_10.2
theorem convex_measure_le_lem_2294 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (z x : W.X) : 0 ≤ W.diff_deriv_eq_lem 𝔭 z x := by
  rw [diff_deriv_eq_lem, ConvexMeasureNs1358.convex_measure_eq_lem_500]
  exact sub_nonneg.2 (W.core_arithmetic_le_lem_6208 𝔭 z x h_step_hyp_14842)
theorem convex_measure_eq_zero_lem_318 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (g : ProjectiveVarieties) (z x : W.X) : W.diff_deriv_eq_lem 𝔭 (g • z) (g • x) = W.diff_deriv_eq_lem 𝔭 z x := by
  rw [diff_deriv_eq_lem, diff_deriv_eq_lem, W.prop_fld_1510 𝔭 g x h_step_hyp_14842, W.prop_fld_1394 𝔭 g z _ h_step_hyp_14842, W.convex_measure_eq_lem_3466]
private theorem convex_measure_eq_zero_lem_246 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (p) : W.convexMeasureDef_398 𝔭 0 p = 0 := by
  rw [← ConvexMeasureNs1358.zero_smul' (0 : W.X), W.convex_measure_eq_lem_1024 𝔭 0 0 p h_step_hyp_14842, NNReal.coe_zero, zero_mul]
theorem convex_measure_le_lem_464 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x : W.X) (p q) : W.convexMeasureDef_398 𝔭 x p - W.convexMeasureDef_398 𝔭 x q ≤ norm_integral_eq_of_measurable_lem x * dist p q := by
  simpa only [W.convex_measure_eq_zero_lem_246 h_step_hyp_14842, sub_zero] using W.core_arithmetic_le_lem_1526 𝔭 x 0 p q h_step_hyp_14842
theorem convex_measure_le_lem_2522 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x y : W.X) (p) :
    W.convexMeasureDef_398 𝔭 x p - W.convexMeasureDef_398 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.core_arithmetic_eq_zero_lem_512 𝔭 _ h_step_hyp_14842, sub_zero] using W.core_arithmetic_le_lem_1526 𝔭 x y p (W.ν 𝔭 0) h_step_hyp_14842
theorem convex_measure_eq_of_cont_lem_12 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) : Continuous fun q : W.X × W.B 𝔭 => W.convexMeasureDef_398 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + norm_integral_eq_of_measurable_lem p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.convex_measure_le_lem_2522 h_step_hyp_14842 q.1 p.1 q.2
    have h₂ := W.convex_measure_le_lem_2522 h_step_hyp_14842 p.1 q.1 q.2
    have h₃ := W.convex_measure_le_lem_464 h_step_hyp_14842 p.1 q.2 p.2
    have h₄ := W.convex_measure_le_lem_464 h_step_hyp_14842 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + norm_integral_eq_of_measurable_lem p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem convex_measure_le_lem_4102 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x z : W.X) : W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 z) ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem z := by
  simpa only [W.core_arithmetic_eq_zero_lem_512 𝔭 x h_step_hyp_14842, sub_zero, W.prop_fld_1890 𝔭 z h_step_hyp_14842] using W.convex_measure_le_lem_464 h_step_hyp_14842 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem convex_measure_le_lem_1556 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (t : ℝ≥0) (x : W.X) : W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (t • x)) = t * norm_integral_eq_of_measurable_lem x ^ 2 := by
  refine le_antisymm ((W.convex_measure_le_lem_4102 h_step_hyp_14842 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.core_arithmetic_le_lem_6208 𝔭 x _ h_step_hyp_14842))
  · rw [ConvexMeasureNs1358.convex_measure_eq_lem_6884]
    ring
  · rw [ConvexMeasureNs1358.convex_measure_eq_lem_5838, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
theorem convex_measure_eq_lem_1870 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {x z : W.X} (hn : norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem z)
    (h : norm_integral_eq_of_measurable_lem z ^ 2 ≤ W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.prop_fld_1284 𝔭 x (W.ν 𝔭 z) h_step_hyp_14842
  rw [W.prop_fld_1890 𝔭 z h_step_hyp_14842, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem abelian_heights_le_lem_270 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.diff_deriv_eq_lem 𝔭 z (t • x) - ς ^ 2 * (t * norm_integral_eq_of_measurable_lem z ^ 2 / 2) ≤ W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (t • x)) +
      W.convexMeasureDef_398 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.convexMeasureDef_398 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.convex_measure_le_lem_4102 h_step_hyp_14842 (x ⊞ ς • z) (t • x)
  have box : norm_integral_eq_of_measurable_lem (x ⊞ ς • z) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + ς ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 + 2 * (ς * tensorLiouvilleDef_126 x z) := by
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.prop_fld_1570, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.convex_measure_eq_lem_6884, ConvexMeasureNs1358.convex_measure_eq_lem_5838,
      mul_pow]
  have mean : norm_integral_eq_of_measurable_lem (x ⊞ ς • z) * norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem x ^ 2 + ς * tensorLiouvilleDef_126 x z + ς ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 / 2 := by
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (x ⊞ ς • z) - norm_integral_eq_of_measurable_lem x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_6884] at upper
  rw [W.convex_measure_le_lem_1556 h_step_hyp_14842, W.convex_measure_eq_lem_1024 𝔭 ς z _ h_step_hyp_14842, diff_deriv_eq_lem, ConvexMeasureNs1358.convex_measure_le_lem_1476]
  linarith
theorem sum_le_lem_466 {ι : Type} [Fintype ι] (𝔭 : ι → CoreArithmeticNs226) (h_step_hyp_14842 : ∀ a, (𝔭 a).ConvexMeasureSitesNs2 R)
    (hd : Pairwise fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.diff_deriv_eq_lem (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * norm_integral_eq_of_measurable_lem z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_le_hyp_12106 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_step_hyp_14842 hd
  have artin_galois_eq_lem_548 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.abelian_heights_le_lem_270 (h_step_hyp_14842 a) x z (t a) ς) (convex_measure_le_lem_756 (h_step_hyp_14842 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.diff_deriv_eq_lem (𝔭 a) z (t a • x) - ς ^ 2 * (t a * norm_integral_eq_of_measurable_lem z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.diff_deriv_eq_lem (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at artin_galois_eq_lem_548
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at artin_galois_eq_lem_548
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem convex_measure_eq_lem_5096 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {S : Set W.X} (h : W.CoreArithmeticNs130 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.core_arithmetic_le_lem_1526 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_step_hyp_14842
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have h_step_hyp_19990 := h y hy y hy
  unfold diff_deriv_eq_lem at hxx hxy hyx h_step_hyp_19990
  have hd := ConvexMeasureNs1358.integral_eq_lem_174 x y
  have hc := ConvexMeasureNs1358.convex_measure_eq_lem_500 x y
  refine le_antisymm (W.prop_fld_1490 𝔭 x y h_step_hyp_14842) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem convex_measure_eq_lem_6610 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {S : Set W.X} (h : W.CoreArithmeticNs130 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = CoreArithmeticNs176.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := ConvexMeasureNs1358.combinatoricsGraphDef_36 x x y
  have right := ConvexMeasureNs1358.combinatoricsGraphDef_36 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine CoreArithmeticNs176.convex_measure_eq_lem_4812 (by norm_num) ?_ ?_
  · rw [W.convex_measure_eq_lem_5096 h_step_hyp_14842 h hx hm, W.convex_measure_eq_lem_5096 h_step_hyp_14842 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.convex_measure_eq_lem_5096 h_step_hyp_14842 h hm hy, W.convex_measure_eq_lem_5096 h_step_hyp_14842 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem convex_measure_prop_lem_1166 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.CoreArithmeticNs130 𝔭 S := by
  intro x hx z hz
  have bound := W.sum_le_lem_466 (fun _ : Unit => 𝔭) (fun _ => h_step_hyp_14842) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.convex_measure_le_lem_2294 h_step_hyp_14842 z x)
private theorem convex_measure_eq_lem_5878 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {S : Set W.X} (h : W.CoreArithmeticNs130 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : ConvexMeasureNs994 W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = CoreArithmeticNs176.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.convex_measure_eq_of_zmod_lem_578, c.combinatorics_graph_eq_lem_6112]
  rw [eq]
  exact W.convex_measure_eq_lem_6610 h_step_hyp_14842 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem convex_measure_prop_lem_632 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.CoreArithmeticNs130 𝔭 S ∧ W.CoreArithmeticNs130 𝔭 S' ∧
      (∀ l, norm_integral_eq_of_measurable_lem (y l) ≤ N) ∧ Pairwise (fun l l' => tensorLiouvilleDef_126 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : ConvexMeasureNs994 W.X _ Γ) (c' : ConvexMeasureNs994 W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, matrix_linear_eq_zero_lem_1342, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have sum_ne_zero_of_abs_lem := CombinatoricsGraphNs450.sum_le_lem_1378 c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using matrix_linear_eq_zero_lem_1342)
  have mvpoly_poly_val_iff_lem_2 := CombinatoricsGraphNs450.sum_le_lem_1378 c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using matrix_linear_eq_zero_lem_1342)
  have artin_galois_eq_lem_4804 := CombinatoricsGraphNs450.sum_le_lem_632 (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.convex_measure_eq_lem_5878 h_step_hyp_14842 hS c hc) (W.convex_measure_eq_lem_5878 h_step_hyp_14842 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.combinatorics_graph_eq_lem_6112, c'.combinatorics_graph_eq_lem_6112, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans sum_ne_zero_of_abs_lem) artin_galois_eq_lem_4804) ?_)
  rw [dist_comm]
  exact (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans mvpoly_poly_val_iff_lem_2
theorem convex_measure_le_lem_808 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (x' x'' ω : W.X) (h : tensorLiouvilleDef_126 x' ω ≤ tensorLiouvilleDef_126 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * norm_integral_eq_of_measurable_lem ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.diff_deriv_eq_lem 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have mvpoly_poly_val_iff_lem_2 : dist p q' ≤ norm_integral_eq_of_measurable_lem ω + δ := by
    linarith [W.prop_fld_1490 𝔭 x' (x' ⊞ ω) h_step_hyp_14842, ConvexMeasureNs1358.convex_measure_le_lem_4016 x' ω]
  have h_le_hyp_2838 : dist p q'' ≤ norm_integral_eq_of_measurable_lem ω + δ := by
    linarith [W.prop_fld_1490 𝔭 x'' (x'' ⊞ ω) h_step_hyp_14842, ConvexMeasureNs1358.convex_measure_le_lem_4016 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, tensorLiouvilleDef_126 x ω + norm_integral_eq_of_measurable_lem ω ^ 2 ≤ W.convexMeasureDef_398 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.convex_measure_eq_lem_500]
    exact (ConvexMeasureNs1358.prop_fld_1086 ω x ω).trans (W.core_arithmetic_le_lem_6208 𝔭 ω _ h_step_hyp_14842)
  have h_le_hyp_7380 : tensorLiouvilleDef_126 x' ω + norm_integral_eq_of_measurable_lem ω ^ 2 ≤ W.convexMeasureDef_398 𝔭 ω (CoreArithmeticNs176.mid q' q'') := by
    refine le_trans ?_ (W.abs_le_lem_368 𝔭 ω h_step_hyp_14842 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have log_eventually_lem_8 : norm_integral_eq_of_measurable_lem ω ^ 2 - dist p (CoreArithmeticNs176.mid q' q'') ^ 2 ≤ 2 * W.diff_deriv_eq_lem 𝔭 ω x' := by
    have IsSumZmodLePred8 := W.convex_measure_le_lem_464 h_step_hyp_14842 ω (CoreArithmeticNs176.mid q' q'') p
    rw [dist_comm _ p] at IsSumZmodLePred8
    rw [diff_deriv_eq_lem, ← hp]
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem ω - dist p (CoreArithmeticNs176.mid q' q''))]
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg mvpoly_poly_val_iff_lem_2 2
  have h_eq_hyp_3100 := pow_le_pow_left₀ dist_nonneg h_le_hyp_2838 2
  linarith

end ConvexMeasureNs1562

end PlacedTensorLiouville.Heights
