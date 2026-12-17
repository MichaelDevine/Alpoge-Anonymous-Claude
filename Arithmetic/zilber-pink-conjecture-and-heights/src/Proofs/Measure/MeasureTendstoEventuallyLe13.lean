module

public import Proofs.Measure.MeasurePrimeCoprime2
import Proofs.Measure.MeasurableMeasureSubgroup3
import Proofs.Metric.DistNnrealFinsetLe16

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)
private theorem aux_le_lem_1866 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) : 0 ≤ 𝔭.depth R := h_step_13091.2.1.tendsto_filter_lem_8.2
theorem aux_le_lem_5689 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (z x : W.X) : 0 ≤ W.aux_decl_368 𝔭 z x := by
  unfold aux_decl_368
  linarith [W.aux_sym_10076 𝔭 z x h_step_13091, AuxNs4291.aux_sym_876 z x]
theorem aux_eq_lem_4545 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (g : aux_sym_7646) (z x : W.X) :
    W.aux_decl_368 𝔭 (g • z) (g • x) = W.aux_decl_368 𝔭 z x := by
  simp only [aux_decl_368, W.fld_1903 𝔭 g x h_step_13091, W.fld_1775 𝔭 g z _ h_step_13091, W.aux_sym_5245]
private theorem aux_eq_zero_lem_461 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (p) : W.aux_sym_5047 𝔭 0 p = 0 := by
  simpa [AuxNs4291.zero_smul'] using W.aux_sym_1544 𝔭 0 0 p h_step_13091
theorem dist_le_lem_37 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x : W.X) (p q) :
    W.aux_sym_5047 𝔭 x p - W.aux_sym_5047 𝔭 x q ≤ aux_sym_2804 x * dist p q := by
  have h := W.aux_sym_2541 𝔭 x 0 p q h_step_13091
  rw [aux_eq_zero_lem_461 W h_step_13091, aux_eq_zero_lem_461 W h_step_13091] at h
  simpa using h
theorem dist_le_lem_236 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x y : W.X) (p) :
    W.aux_sym_5047 𝔭 x p - W.aux_sym_5047 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  have h := W.aux_sym_2541 𝔭 x y p (W.ν 𝔭 0) h_step_13091
  rw [W.aux_sym_5405 𝔭 x h_step_13091, W.aux_sym_5405 𝔭 y h_step_13091] at h
  linarith
theorem continuous_lem_39 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) :
    Continuous fun q : W.X × W.B 𝔭 => W.aux_sym_5047 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun q : W.X × W.B 𝔭 =>
    dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + aux_sym_2804 q₀.1 * dist q.2 q₀.2) (fun q => ?_) ?_
  · have a := dist_le_lem_236 W h_step_13091 q₀.1 q.1 q.2
    have b := dist_le_lem_37 W h_step_13091 q₀.1 q₀.2 q.2
    rw [dist_comm q₀.1] at a
    rw [dist_comm q₀.2] at b
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [dist_le_lem_236 W h_step_13091 q.1 q₀.1 q.2, dist_le_lem_37 W h_step_13091 q₀.1 q.2 q₀.2]
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + aux_sym_2804 q₀.1 * dist q.2 q₀.2).tendsto' q₀ 0 (by simp)
private theorem aux_le_lem_10035 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x z : W.X) :
    W.aux_sym_5047 𝔭 x (W.ν 𝔭 z) ≤ aux_sym_2804 x * aux_sym_2804 z := by
  have h := dist_le_lem_37 W h_step_13091 x (W.ν 𝔭 z) (W.ν 𝔭 0)
  rwa [W.aux_sym_5405 𝔭 x h_step_13091, sub_zero, W.dist_fld_11 𝔭 z h_step_13091] at h
theorem eq_of_nnreal_lem_191 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (t : ℝ≥0) (x : W.X) :
    W.aux_sym_5047 𝔭 x (W.ν 𝔭 (t • x)) = t * aux_sym_2804 x ^ 2 := by
  have up := aux_le_lem_10035 W h_step_13091 x (t • x)
  have lo := W.aux_sym_10076 𝔭 x (t • x) h_step_13091
  rw [AuxNs4291.aux_eq_lem_14871] at up
  rw [AuxNs4291.eq_of_nnreal_lem_418, ← AuxNs4291.aux_sym_9005] at lo
  exact le_antisymm (up.trans_eq (by ring)) lo
theorem aux_eq_lem_4009 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {x z : W.X} (hn : aux_sym_2804 x = aux_sym_2804 z)
    (h : aux_sym_2804 z ^ 2 ≤ W.aux_sym_5047 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have key := W.dist_fld_8 𝔭 x (W.ν 𝔭 z) h_step_13091
  rw [W.dist_fld_11 𝔭 z h_step_13091, hn] at key
  have d0 : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ≤ 0 := by
    nlinarith [dist_nonneg (x := W.ν 𝔭 z) (y := W.ν 𝔭 x)]
  exact (dist_le_zero.1 d0).symm
private theorem aux_le_lem_2147 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.aux_decl_368 𝔭 z (t • x) - ς ^ 2 * (t * aux_sym_2804 z ^ 2 / 2) ≤ W.aux_sym_5047 𝔭 x (W.ν 𝔭 (t • x)) +
      W.aux_sym_5047 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.aux_sym_5047 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have hu : aux_sym_2804 (x ⊞ ς • z) ^ 2 = aux_sym_2804 x ^ 2 + (ς : ℝ) ^ 2 * aux_sym_2804 z ^ 2 + 2 * ς * aux_sym_6129 x z := by
    simp only [AuxNs4291.aux_sym_9005, AuxNs4291.fld_2006, AuxNs4291.aux_sym_3973, AuxNs4291.eq_of_nnreal_lem_418]
    ring
  have hb := aux_le_lem_10035 W h_step_13091 (x ⊞ ς • z) (t • x)
  rw [AuxNs4291.aux_eq_lem_14871] at hb
  rw [aux_decl_368, AuxNs4291.aux_sym_3973, eq_of_nnreal_lem_191 W h_step_13091, W.aux_sym_1544 𝔭 ς z _ h_step_13091]
  nlinarith [mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg (aux_sym_2804 (x ⊞ ς • z) - aux_sym_2804 x))]
theorem sum_le_of_eventually_nhds_lem {ι : Type} [Fintype ι] (𝔭 : ι → aux_sym_360) (h_step_13091 : ∀ a, (𝔭 a).AuxNs149 R)
    (hd : Pairwise fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d)
    (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.aux_decl_368 (𝔭 a) z (t a • x) ≤ d := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ a, (𝔭 a).depth R * ((t a : ℝ) * aux_sym_2804 z ^ 2 / 2) := ⟨_, rfl⟩
  have lim : Tendsto (fun ς : ℝ≥0 => d + (ς : ℝ) * C) (𝓝[>] 0) (𝓝 d) := by
    have hc := (by fun_prop : Continuous fun ς : ℝ≥0 => d + (ς : ℝ) * C).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_step_43546 hpos
  have h_step_47541 : (0 : ℝ) < ς := NNReal.coe_pos.2 hpos
  have hcol := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_step_13091 hd
  beta_reduce at hcol
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (aux_le_lem_2147 W (h_step_13091 a) x z (t a) ς) (aux_le_lem_1866 (h_step_13091 a))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hC,
    mul_left_comm _ (ς : ℝ), mul_left_comm _ ((ς : ℝ) ^ 2), ← Finset.mul_sum] at hsum
  refine le_of_mul_le_mul_left ?_ h_step_47541
  nlinarith
theorem dist_eq_lem_106 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {S : Set W.X} (h : W.AuxNs259 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) : dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  simp only [AuxNs259, aux_decl_368, sub_eq_zero] at h
  have sq : dist x y ^ 2 ≤ dist x y * dist (W.ν 𝔭 x) (W.ν 𝔭 y) := by
    linarith [W.aux_sym_2541 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_step_13091, AuxNs4291.aux_sym_4449 x y, AuxNs4291.aux_sym_876 x y,
      h x hx x hx, h x hx y hy, h y hy x hx, h y hy y hy]
  refine le_antisymm (W.dist_fld_9 𝔭 x y h_step_13091) ?_
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := W.ν 𝔭 x) (y := W.ν 𝔭 y),
    W.dist_fld_9 𝔭 x y h_step_13091]
theorem nnreal_eq_lem_77 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {S : Set W.X} (h : W.AuxNs259 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = AuxNs355.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have g := AuxNs355.dist_le_lem_306 (W.ν 𝔭 x) (W.ν 𝔭 y) (W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_eq_lem_106 W h_step_13091 h hm hx, dist_eq_lem_106 W h_step_13091 h hm hy,
    dist_eq_lem_106 W h_step_13091 h hx hy] at g
  have c1 := AuxNs4291.aux_decl_458 x x y
  have c2 := AuxNs4291.aux_decl_458 y x y
  rw [dist_self, dist_comm x ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c1
  rw [dist_self, dist_comm y x, dist_comm y ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c2
  apply dist_le_zero.1
  show dist _ (AuxNs355.aux_sym_3431 (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2)) ≤ 0
  nlinarith [dist_nonneg (x := W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (y := AuxNs355.aux_sym_3431 (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2))]
theorem of_nnreal_lem_327 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) :
    W.AuxNs259 𝔭 S := by
  intro x hx z hz
  have hs := sum_le_of_eventually_nhds_lem W (fun _ : Unit => 𝔭) (fun _ => h_step_13091)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς]; simp) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hs
  refine le_antisymm ?_ (aux_le_lem_5689 W h_step_13091 z x)
  nlinarith
private theorem nnreal_lem_49 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {S : Set W.X} (h : W.AuxNs259 𝔭 S) {ι : Type}
    [Fintype ι] {Γ : ι → ι → ℝ} (c : AuxNs3236 W.X ι Γ) (hc : Set.range c.comb ⊆ S)
    (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) =
      AuxNs355.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have hm : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.aux_sym_9718, c.aux_sym_10549]
  rw [hm]
  exact nnreal_eq_lem_77 W h_step_13091 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hm ▸ hc ⟨_, rfl⟩)
theorem dist_le_of_option_lem {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.AuxNs259 𝔭 S ∧ W.AuxNs259 𝔭 S' ∧
      (∀ l, aux_sym_2804 (y l) ≤ N) ∧ Pairwise (fun l l' => aux_sym_6129 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : AuxNs3236 W.X _ Γ)
        (c' : AuxNs3236 W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have key : ∀ j : ℕ, dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e + 2 * √((1 / 2) ^ j * N ^ 2) := by
    intro j
    obtain ⟨y, S, S', hS, hS', hN, h_step_6597, ⟨Γ, Γ', c, c', hc, hc', hx, hx', hy⟩, h_step_18966⟩ :=
      h (2 ^ j)
    have h_step_47938 := DistNnrealNs5.dist_nnreal_le_lem_11 (f := fun a => W.ν 𝔭 (c.comb a))
      (f' := fun a => W.ν 𝔭 (c'.comb a)) (nnreal_lem_49 W h_step_13091 hS c hc) (nnreal_lem_49 W h_step_13091 hS' c' hc')
      j (fun l => Pi.single none 1 + Pi.single (some l) 1)
      (fun l => Pi.single none 1 + Pi.single (some l) 1) fun l => by
        rw [c.aux_sym_10549, c'.aux_sym_10549, hx, hx', (hy l).1, (hy l).2]
        exact h_step_18966 l
    have box {Γ₀} (c₀ : AuxNs3236 W.X _ Γ₀)
        (e₀ : ∀ l, c₀.comb (Pi.single (some l) 1) = y l) :=
      DistNnrealNs5.dist_nnreal_le_lem_27 c₀ j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
        (fun l => by rw [e₀ l]; exact hN l)
        fun k l aux_sym_8910 => by beta_reduce; rw [e₀, e₀]; exact h_step_6597 aux_sym_8910
    have d1 := box c fun l => (hy l).1
    have d2 := box c' fun l => (hy l).2
    beta_reduce at h_step_47938 d1 d2
    rw [hx] at d1
    rw [hx'] at d2
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((W.dist_fld_9 𝔭 _ _ h_step_13091).trans d1)
      h_step_47938) ((dist_comm _ _).trans_le ((W.dist_fld_9 𝔭 _ _ h_step_13091).trans d2))).trans_eq (by ring))
  have lim : Tendsto (fun j : ℕ => e + 2 * √((1 / 2 : ℝ) ^ j * N ^ 2)) atTop
      (𝓝 (e + 2 * √(0 * N ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).sqrt))
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim key
theorem dist_le_lem_67 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x' x'' ω : W.X) (h : aux_sym_6129 x' ω ≤ aux_sym_6129 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * aux_sym_2804 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.aux_decl_368 𝔭 ω x' := by
  have hb (y : W.X) : aux_sym_6129 y ω + aux_sym_2804 ω ^ 2 ≤ W.aux_sym_5047 𝔭 ω (W.ν 𝔭 (y ⊞ ω)) := by
    have := AuxNs4291.fld_1384 ω y ω
    rw [AuxNs4291.aux_sym_876 ω y, ← AuxNs4291.aux_sym_9005] at this
    exact this.trans (W.aux_sym_10076 𝔭 ω _ h_step_13091)
  have cc := W.aux_sym_1938 𝔭 ω h_step_13091 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have lp := dist_le_lem_37 W h_step_13091 ω (AuxNs355.aux_sym_3431 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)) (W.ν 𝔭 x')
  have cn := AuxNs355.dist_le_lem_306 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (W.ν 𝔭 x') (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have e1 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x' ⊞ ω)) ≤ aux_sym_2804 ω :=
    (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (AuxNs4291.dist_le_lem_356 x' ω)
  have e2 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x'' ⊞ ω)) ≤ dist (W.ν 𝔭 x') (W.ν 𝔭 x'') + aux_sym_2804 ω := by
    linarith [dist_triangle (W.ν 𝔭 x') (W.ν 𝔭 x'') (W.ν 𝔭 (x'' ⊞ ω)),
      (W.dist_fld_9 𝔭 _ _ h_step_13091).trans (AuxNs4291.dist_le_lem_356 x'' ω)]
  set m := AuxNs355.aux_sym_3431 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
  rw [dist_comm m] at lp
  unfold aux_decl_368
  linarith [hb x', hb x'', sq_nonneg (aux_sym_2804 ω - dist (W.ν 𝔭 x') m),
    pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2,
    mul_nonneg (dist_nonneg (x := W.ν 𝔭 x') (y := W.ν 𝔭 x'')) (dist_nonneg (x := ω) (y := 0)),
    sq_nonneg (dist (W.ν 𝔭 x') (W.ν 𝔭 x''))]
end AuxStruct239

end aux_sym_4249.AuxNs1028
