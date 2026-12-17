module

public import Proofs.Measure.MeasurePrimeCoprime2
import Proofs.Measure.MeasurableMeasureSubgroup
import Proofs.Metric.DistNnrealFinsetLe5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)
private theorem aux_le_lem_1866 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) : 0 ≤ 𝔭.depth R := h_step_13091.2.1.tendsto_filter_lem_8.2
theorem aux_le_lem_5689 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (z x : W.X) : 0 ≤ W.aux_decl_368 𝔭 z x := by
  rw [aux_decl_368, AuxNs4291.aux_sym_876]
  exact sub_nonneg.2 (W.aux_sym_10076 𝔭 z x h_step_13091)
theorem aux_eq_lem_4545 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (g : aux_sym_7646) (z x : W.X) : W.aux_decl_368 𝔭 (g • z) (g • x) = W.aux_decl_368 𝔭 z x := by
  rw [aux_decl_368, aux_decl_368, W.fld_1903 𝔭 g x h_step_13091, W.fld_1775 𝔭 g z _ h_step_13091, W.aux_sym_5245]
private theorem aux_eq_zero_lem_461 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (p) : W.aux_sym_5047 𝔭 0 p = 0 := by
  rw [← AuxNs4291.zero_smul' (0 : W.X), W.aux_sym_1544 𝔭 0 0 p h_step_13091, NNReal.coe_zero, zero_mul]
theorem dist_le_lem_37 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x : W.X) (p q) : W.aux_sym_5047 𝔭 x p - W.aux_sym_5047 𝔭 x q ≤ aux_sym_2804 x * dist p q := by
  simpa only [W.aux_eq_zero_lem_461 h_step_13091, sub_zero] using W.aux_sym_2541 𝔭 x 0 p q h_step_13091
theorem dist_le_lem_236 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x y : W.X) (p) :
    W.aux_sym_5047 𝔭 x p - W.aux_sym_5047 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.aux_sym_5405 𝔭 _ h_step_13091, sub_zero] using W.aux_sym_2541 𝔭 x y p (W.ν 𝔭 0) h_step_13091
theorem continuous_lem_39 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) : Continuous fun q : W.X × W.B 𝔭 => W.aux_sym_5047 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + aux_sym_2804 p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.dist_le_lem_236 h_step_13091 q.1 p.1 q.2
    have h₂ := W.dist_le_lem_236 h_step_13091 p.1 q.1 q.2
    have h₃ := W.dist_le_lem_37 h_step_13091 p.1 q.2 p.2
    have h₄ := W.dist_le_lem_37 h_step_13091 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + aux_sym_2804 p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem aux_le_lem_10035 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x z : W.X) : W.aux_sym_5047 𝔭 x (W.ν 𝔭 z) ≤ aux_sym_2804 x * aux_sym_2804 z := by
  simpa only [W.aux_sym_5405 𝔭 x h_step_13091, sub_zero, W.dist_fld_11 𝔭 z h_step_13091] using W.dist_le_lem_37 h_step_13091 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem eq_of_nnreal_lem_191 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (t : ℝ≥0) (x : W.X) : W.aux_sym_5047 𝔭 x (W.ν 𝔭 (t • x)) = t * aux_sym_2804 x ^ 2 := by
  refine le_antisymm ((W.aux_le_lem_10035 h_step_13091 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.aux_sym_10076 𝔭 x _ h_step_13091))
  · rw [AuxNs4291.aux_eq_lem_14871]
    ring
  · rw [AuxNs4291.eq_of_nnreal_lem_418, AuxNs4291.aux_sym_9005]
theorem aux_eq_lem_4009 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {x z : W.X} (hn : aux_sym_2804 x = aux_sym_2804 z)
    (h : aux_sym_2804 z ^ 2 ≤ W.aux_sym_5047 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.dist_fld_8 𝔭 x (W.ν 𝔭 z) h_step_13091
  rw [W.dist_fld_11 𝔭 z h_step_13091, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem aux_le_lem_2147 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.aux_decl_368 𝔭 z (t • x) - ς ^ 2 * (t * aux_sym_2804 z ^ 2 / 2) ≤ W.aux_sym_5047 𝔭 x (W.ν 𝔭 (t • x)) +
      W.aux_sym_5047 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.aux_sym_5047 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.aux_le_lem_10035 h_step_13091 (x ⊞ ς • z) (t • x)
  have box : aux_sym_2804 (x ⊞ ς • z) ^ 2 = aux_sym_2804 x ^ 2 + ς ^ 2 * aux_sym_2804 z ^ 2 + 2 * (ς * aux_sym_6129 x z) := by
    rw [AuxNs4291.aux_sym_9005, AuxNs4291.fld_2006, ← AuxNs4291.aux_sym_9005, ← AuxNs4291.aux_sym_9005, AuxNs4291.aux_eq_lem_14871, AuxNs4291.eq_of_nnreal_lem_418,
      mul_pow]
  have mean : aux_sym_2804 (x ⊞ ς • z) * aux_sym_2804 x ≤ aux_sym_2804 x ^ 2 + ς * aux_sym_6129 x z + ς ^ 2 * aux_sym_2804 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (aux_sym_2804 (x ⊞ ς • z) - aux_sym_2804 x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [AuxNs4291.aux_eq_lem_14871] at upper
  rw [W.eq_of_nnreal_lem_191 h_step_13091, W.aux_sym_1544 𝔭 ς z _ h_step_13091, aux_decl_368, AuxNs4291.aux_sym_3973]
  linarith
theorem sum_le_of_eventually_nhds_lem {ι : Type} [Fintype ι] (𝔭 : ι → aux_sym_360) (h_step_13091 : ∀ a, (𝔭 a).AuxNs149 R)
    (hd : Pairwise fun a a' => (𝔭 a).AuxNs5081 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.aux_decl_368 (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * aux_sym_2804 z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_step_43546 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_step_13091 hd
  have aux_sym_805 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.aux_le_lem_2147 (h_step_13091 a) x z (t a) ς) (aux_le_lem_1866 (h_step_13091 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.aux_decl_368 (𝔭 a) z (t a • x) - ς ^ 2 * (t a * aux_sym_2804 z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.aux_decl_368 (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at aux_sym_805
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at aux_sym_805
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem dist_eq_lem_106 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {S : Set W.X} (h : W.AuxNs259 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.aux_sym_2541 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_step_13091
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have h_step_17688 := h y hy y hy
  unfold aux_decl_368 at hxx hxy hyx h_step_17688
  have hd := AuxNs4291.aux_sym_4449 x y
  have hc := AuxNs4291.aux_sym_876 x y
  refine le_antisymm (W.dist_fld_9 𝔭 x y h_step_13091) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem nnreal_eq_lem_77 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {S : Set W.X} (h : W.AuxNs259 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = AuxNs355.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := AuxNs4291.aux_decl_458 x x y
  have right := AuxNs4291.aux_decl_458 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine AuxNs355.eq_of_dist_lem_12 (by norm_num) ?_ ?_
  · rw [W.dist_eq_lem_106 h_step_13091 h hx hm, W.dist_eq_lem_106 h_step_13091 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.dist_eq_lem_106 h_step_13091 h hm hy, W.dist_eq_lem_106 h_step_13091 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem of_nnreal_lem_327 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.AuxNs259 𝔭 S := by
  intro x hx z hz
  have bound := W.sum_le_of_eventually_nhds_lem (fun _ : Unit => 𝔭) (fun _ => h_step_13091) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.aux_le_lem_5689 h_step_13091 z x)
private theorem nnreal_lem_49 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {S : Set W.X} (h : W.AuxNs259 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : AuxNs3236 W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = AuxNs355.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.aux_sym_9718, c.aux_sym_10549]
  rw [eq]
  exact W.nnreal_eq_lem_77 h_step_13091 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem dist_le_of_option_lem {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.AuxNs259 𝔭 S ∧ W.AuxNs259 𝔭 S' ∧
      (∀ l, aux_sym_2804 (y l) ≤ N) ∧ Pairwise (fun l l' => aux_sym_6129 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : AuxNs3236 W.X _ Γ) (c' : AuxNs3236 W.X _ Γ'),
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
  obtain ⟨y, S, S', hS, hS', hN, aux_sym_8686, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have aux_sym_3679 := DistNnrealNs5.dist_nnreal_le_lem_27 c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using aux_sym_8686)
  have aux_sym_827 := DistNnrealNs5.dist_nnreal_le_lem_27 c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using aux_sym_8686)
  have aux_sym_5298 := DistNnrealNs5.dist_nnreal_le_lem_11 (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.nnreal_lem_49 h_step_13091 hS c hc) (W.nnreal_lem_49 h_step_13091 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.aux_sym_10549, c'.aux_sym_10549, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.dist_fld_9 𝔭 _ _ h_step_13091).trans aux_sym_3679) aux_sym_5298) ?_)
  rw [dist_comm]
  exact (W.dist_fld_9 𝔭 _ _ h_step_13091).trans aux_sym_827
theorem dist_le_lem_67 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (x' x'' ω : W.X) (h : aux_sym_6129 x' ω ≤ aux_sym_6129 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * aux_sym_2804 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.aux_decl_368 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have aux_sym_827 : dist p q' ≤ aux_sym_2804 ω + δ := by
    linarith [W.dist_fld_9 𝔭 x' (x' ⊞ ω) h_step_13091, AuxNs4291.dist_le_lem_356 x' ω]
  have h_step_10437 : dist p q'' ≤ aux_sym_2804 ω + δ := by
    linarith [W.dist_fld_9 𝔭 x'' (x'' ⊞ ω) h_step_13091, AuxNs4291.dist_le_lem_356 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, aux_sym_6129 x ω + aux_sym_2804 ω ^ 2 ≤ W.aux_sym_5047 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_876]
    exact (AuxNs4291.fld_1384 ω x ω).trans (W.aux_sym_10076 𝔭 ω _ h_step_13091)
  have h_step_26415 : aux_sym_6129 x' ω + aux_sym_2804 ω ^ 2 ≤ W.aux_sym_5047 𝔭 ω (AuxNs355.mid q' q'') := by
    refine le_trans ?_ (W.aux_sym_1938 𝔭 ω h_step_13091 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have aux_sym_3399 : aux_sym_2804 ω ^ 2 - dist p (AuxNs355.mid q' q'') ^ 2 ≤ 2 * W.aux_decl_368 𝔭 ω x' := by
    have aux_sym_10973 := W.dist_le_lem_37 h_step_13091 ω (AuxNs355.mid q' q'') p
    rw [dist_comm _ p] at aux_sym_10973
    rw [aux_decl_368, ← hp]
    nlinarith [sq_nonneg (aux_sym_2804 ω - dist p (AuxNs355.mid q' q''))]
  have cn := AuxNs355.dist_le_lem_113 q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg aux_sym_827 2
  have h_step_17761 := pow_le_pow_left₀ dist_nonneg h_step_10437 2
  linarith

end AuxStruct239

end aux_sym_4249.AuxNs1028
