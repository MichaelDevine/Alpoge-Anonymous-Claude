module

public import Proofs.General.AuxModule46

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

class AuxNs4291 (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  aux_sym_6129 : X → X → ℝ
  aux_sym_876 : ∀ x y, aux_sym_6129 x y = aux_sym_6129 y x
  aux_sym_4449 : ∀ x y, dist x y ^ 2 = aux_sym_6129 x x + aux_sym_6129 y y - 2 * aux_sym_6129 x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  aux_sym_3973 : ∀ (t : ℝ≥0) x y, aux_sym_6129 (t • x) y = t * aux_sym_6129 x y
  fld_1384 : ∀ z x y, aux_sym_6129 z x + aux_sym_6129 z y ≤ aux_sym_6129 z (box x y)
  aux_sym_7494 : ∀ x y, box x y = box y x
  aux_sym_4274 : ∀ x, box x 0 = x
  aux_sym_7451 : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  aux_sym_3554 : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  fld_2006 : ∀ x y, aux_sym_6129 (box x y) (box x y) = aux_sym_6129 x x + aux_sym_6129 y y + 2 * aux_sym_6129 x y
  dist_fld_4 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export AuxNs4291 (aux_sym_6129)
infixl:65 " ⊞ " => AuxNs4291.box

noncomputable abbrev aux_sym_2804 {X : Type*} [AuxNs4291 X] (x : X) : ℝ := dist x 0

section aux_sym_8163
variable {Y : Type*} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y]
theorem aux_eq_lem_12724 (x y : Y) : aux_sym_10020.aux_sym_6129 x y = aux_sym_10020.aux_sym_6129 y x := by
  exact aux_sym_10020.aux_sym_876 x y
theorem dist_eq_lem_34 (x y : Y) : dist x y ^ 2 = aux_sym_10020.aux_sym_6129 x x + aux_sym_10020.aux_sym_6129 y y - 2 * aux_sym_10020.aux_sym_6129 x y := by
  rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_sym_2604]
theorem eq_of_nnreal_lem_55 (t : ℝ≥0) (x y : Y) : aux_sym_10020.aux_sym_6129 (t • x) y = t * aux_sym_10020.aux_sym_6129 x y := by
  exact aux_sym_10020.aux_sym_1725 t x y
theorem aux_eq_lem_11435 (x y : Y) : aux_sym_10020.box x y = aux_sym_10020.box y x := by
  exact aux_sym_10020.aux_sym_7494 x y
theorem aux_eq_lem_2807 (x : Y) : aux_sym_10020.box x 0 = x := by
  exact aux_sym_10020.aux_sym_4274 x
theorem eq_of_nnreal_lem_217 (t : ℝ≥0) (x y : Y) : t • aux_sym_10020.box x y = aux_sym_10020.box (t • x) (t • y) := by
  exact aux_sym_10020.aux_sym_7451 t x y
theorem eq_of_nnreal_lem_524 (s t : ℝ≥0) (x : Y) : aux_sym_10020.box (s • x) (t • x) = (s + t) • x := by
  exact aux_sym_10020.aux_sym_2792 s t x
theorem aux_lem_25032 (x y : Y) : aux_sym_10020.aux_sym_6129 (aux_sym_10020.box x y) (aux_sym_10020.box x y) =
    aux_sym_10020.aux_sym_6129 x x + aux_sym_10020.aux_sym_6129 y y + 2 * aux_sym_10020.aux_sym_6129 x y := by
  rw [aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_eq_lem_15214, aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_sym_2604]
theorem dist_le_lem_370 (x y y' : Y) : dist (aux_sym_10020.box x y) (aux_sym_10020.box x y') ≤ dist y y' := by
  have h := aux_sym_10020.dist_lem_19 x y x y'
  rwa [dist_self, zero_add] at h
end aux_sym_8163

@[reducible] noncomputable def AuxNs4291.nnrealDef {Y : Type*} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, aux_sym_10020.box x y ∈ S) :
    AuxNs4291 S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨aux_sym_10020.box x.1 y.1, hb _ x.2 _ y.2⟩
  aux_sym_6129 x y := aux_sym_10020.aux_sym_6129 x.1 y.1
  aux_sym_876 x y := aux_eq_lem_12724 x.1 y.1
  aux_sym_4449 x y := dist_eq_lem_34 x.1 y.1
  zero_smul' x := Subtype.ext (aux_sym_10020.zero_smul' x.1)
  aux_sym_3973 t x y := eq_of_nnreal_lem_55 t x.1 y.1
  fld_1384 z x y := aux_sym_10020.aux_lem_27896 z.1 x.1 y.1
  aux_sym_7494 x y := Subtype.ext (aux_eq_lem_11435 x.1 y.1)
  aux_sym_4274 x := Subtype.ext (aux_eq_lem_2807 x.1)
  aux_sym_7451 t x y := Subtype.ext (eq_of_nnreal_lem_217 t x.1 y.1)
  aux_sym_3554 s t x := Subtype.ext (eq_of_nnreal_lem_524 s t x.1)
  fld_2006 x y := aux_lem_25032 x.1 y.1
  dist_fld_4 x y y' := dist_le_lem_370 x.1 y.1 y'.1

namespace AuxNs4291
variable {X : Type*} [AuxNs4291 X]
@[simp] theorem aux_eq_zero_lem_879 (x : X) : aux_sym_6129 0 x = 0 := by
  have h := aux_sym_3973 (0 : ℝ≥0) x x
  rwa [zero_smul', NNReal.coe_zero, zero_mul] at h
@[simp] theorem aux_eq_zero_lem_2037 (x : X) : aux_sym_6129 x 0 = 0 := by
  rw [aux_sym_876]
  exact aux_eq_zero_lem_879 x
theorem aux_sym_9005 (x : X) : aux_sym_2804 x ^ 2 = aux_sym_6129 x x := by
  have h := aux_sym_4449 x 0
  simp only [aux_eq_zero_lem_2037, mul_zero, add_zero, sub_zero] at h
  exact h
@[simp] theorem eq_zero_of_nnreal_lem_29 (t : ℝ≥0) : t • (0 : X) = 0 := by
  calc t • (0 : X) = t • ((0 : ℝ≥0) • (0 : X)) := by rw [zero_smul']
    _ = (t * 0) • (0 : X) := (mul_smul t 0 (0 : X)).symm
    _ = 0 := by rw [mul_zero, zero_smul']
theorem eq_of_nnreal_lem_418 (t : ℝ≥0) (x y : X) : aux_sym_6129 x (t • y) = t * aux_sym_6129 x y := by
  rw [aux_sym_876 x (t • y), aux_sym_3973, aux_sym_876 y x]
theorem aux_sym_4277 (x y : X) : aux_sym_6129 x y = (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - dist x y ^ 2) / 2 := by
  have h := aux_sym_4449 x y
  rw [aux_sym_9005, aux_sym_9005]
  linarith
theorem aux_le_lem_2748 (x y : X) : |aux_sym_6129 x y| ≤ aux_sym_2804 x * aux_sym_2804 y := by
  have aux_sym_10764 : dist x y ≤ aux_sym_2804 x + aux_sym_2804 y := dist_triangle_right x y 0
  have h_step_7145 : |aux_sym_2804 x - aux_sym_2804 y| ≤ dist x y := abs_dist_sub_le x y 0
  have hd : 0 ≤ dist x y := dist_nonneg
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  have hy : 0 ≤ aux_sym_2804 y := dist_nonneg
  have h_step_38087 : dist x y ^ 2 ≤ (aux_sym_2804 x + aux_sym_2804 y) ^ 2 := pow_le_pow_left₀ hd aux_sym_10764 2
  have h_step_2193 : (aux_sym_2804 x - aux_sym_2804 y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h_step_7145 2
  rw [aux_sym_4277, abs_le]
  constructor <;> nlinarith
theorem dist_eq_of_nnreal_lem (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : dist (t • x) (t • y) ^ 2 = ((t : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, aux_sym_4449, aux_sym_4449, aux_sym_3973, aux_sym_3973, eq_of_nnreal_lem_418, eq_of_nnreal_lem_418, aux_sym_3973, eq_of_nnreal_lem_418]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).1 hsq
theorem aux_eq_lem_14871 (t : ℝ≥0) (x : X) : aux_sym_2804 (t • x) = t * aux_sym_2804 x := by
  unfold aux_sym_2804
  conv_lhs => rw [← eq_zero_of_nnreal_lem_29 (X := X) t]
  exact dist_eq_of_nnreal_lem t x 0
theorem dist_eq_lem_125 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * aux_sym_2804 x := by
  have hsq : dist (s • x) (t • x) ^ 2 = (|(s : ℝ) - t| * aux_sym_2804 x) ^ 2 := by
    rw [mul_pow, sq_abs, aux_sym_9005, aux_sym_4449]
    simp only [aux_sym_3973, eq_of_nnreal_lem_418]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
theorem dist_le_lem_287 (x y y' : X) : aux_sym_6129 x y - aux_sym_6129 x y' ≤ aux_sym_2804 x * dist y y' := by
  set d := dist y y'
  set K := aux_sym_6129 y y + 2 * aux_sym_2804 y * d + d ^ 2
  have bound : ∀ t : ℝ≥0, t * (2 * (aux_sym_6129 x y - aux_sym_6129 x y' - aux_sym_2804 x * d)) ≤ K := by
    intro t
    have h_step_35581 : dist (t • x) y' ≤ dist (t • x) y + d := dist_triangle (t • x) y y'
    have hsq : dist (t • x) y' ^ 2 ≤ (dist (t • x) y + d) ^ 2 := pow_le_pow_left₀ dist_nonneg h_step_35581 2
    have h_step_54295 : dist (t • x) y ≤ t * aux_sym_2804 x + aux_sym_2804 y :=
      calc dist (t • x) y ≤ aux_sym_2804 (t • x) + aux_sym_2804 y := dist_triangle_right _ _ _
        _ = t * aux_sym_2804 x + aux_sym_2804 y := by rw [aux_eq_lem_14871]
    have hd : 0 ≤ d := dist_nonneg
    have hy' : 0 ≤ aux_sym_6129 y' y' := by rw [← aux_sym_9005]; positivity
    have hmul : dist (t • x) y * d ≤ (t * aux_sym_2804 x + aux_sym_2804 y) * d := mul_le_mul_of_nonneg_right h_step_54295 hd
    rw [add_sq, aux_sym_4449 (t • x) y, aux_sym_4449 (t • x) y', aux_sym_3973 t x y, aux_sym_3973 t x y'] at hsq
    nlinarith
  by_contra hlt
  have hpos : 0 < 2 * (aux_sym_6129 x y - aux_sym_6129 x y' - aux_sym_2804 x * d) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * (aux_sym_6129 x y - aux_sym_6129 x y' - aux_sym_2804 x * d)))
  rw [div_lt_iff₀ hpos] at hn
  have := bound n
  push_cast at this
  linarith
theorem dist_le_lem_106 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  have h1 : dist (x ⊞ y) (x' ⊞ y) ≤ dist x x' := by
    rw [aux_sym_7494 x y, aux_sym_7494 x' y]
    exact dist_fld_4 y x x'
  have h2 : dist (x' ⊞ y) (x' ⊞ y') ≤ dist y y' := dist_fld_4 x' y y'
  linarith [dist_triangle (x ⊞ y) (x' ⊞ y) (x' ⊞ y')]
theorem dist_le_lem_356 (x y : X) : dist x (x ⊞ y) ≤ aux_sym_2804 y := by
  have h := dist_fld_4 x 0 y
  rw [aux_sym_4274, dist_comm (0 : X) y] at h
  exact h
theorem aux_decl_458 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have aux_sym_903 := fld_1384 z x y
  simp only [aux_sym_4449, aux_sym_3973, eq_of_nnreal_lem_418, fld_2006]
  push_cast
  nlinarith
theorem continuous_lem_125 : Continuous fun p : X × X => aux_sym_6129 p.1 p.2 := by
  have h : (fun p : X × X => aux_sym_6129 p.1 p.2) = fun p => (aux_sym_2804 p.1 ^ 2 + aux_sym_2804 p.2 ^ 2 - dist p.1 p.2 ^ 2) / 2 := by
    funext p
    exact aux_sym_4277 p.1 p.2
  rw [h]
  fun_prop
theorem continuous_lem_69 : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun q : X × X => dist q.1 p.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => dist_le_lem_106 q.1 p.1 q.2 p.2) hlim
theorem continuous_nnreal_lem : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * aux_sym_2804 p.2 := by
    intro q
    have := dist_triangle (q.1 • q.2) (q.1 • p.2) (p.1 • p.2)
    rwa [dist_eq_of_nnreal_lem, dist_eq_lem_125] at this
  have hlim : Tendsto (fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * aux_sym_2804 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * aux_sym_2804 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) hle hlim
end AuxNs4291

structure AuxNs3236 (X : Type*) [AuxNs4291 X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  aux_sym_10549 : ∀ a b, comb (a + b) = comb a ⊞ comb b
  aux_sym_9718 : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  aux_sym_6209 : ∀ a b, aux_sym_6129 (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace AuxNs3236
variable {X : Type*} [AuxNs4291 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : AuxNs3236 X ι Γ)
theorem aux_sym_6338 : c.comb 0 = 0 := by
  have h := c.aux_sym_9718 0 0
  rw [zero_smul, AuxNs4291.zero_smul'] at h
  exact h
theorem dist_sum_eq_of_nnreal_lem (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  have hsym : 2 * aux_sym_6129 (c.comb a) (c.comb b) = aux_sym_6129 (c.comb a) (c.comb b) + aux_sym_6129 (c.comb b) (c.comb a) := by
    rw [AuxNs4291.aux_sym_876 (c.comb b) (c.comb a)]
    ring
  rw [AuxNs4291.aux_sym_4449, hsym]
  simp only [c.aux_sym_6209, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem continuous_lem_96 : Continuous c.comb := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have aux_sym_4336 : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.dist_sum_eq_of_nnreal_lem, Real.sqrt_sq dist_nonneg]
  rw [aux_sym_4336]
  have hc : Continuous fun a : ι → ℝ≥0 => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by fun_prop
  simpa using hc.tendsto b
theorem sum_eq_of_nnreal_lem_6 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    aux_sym_6129 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * aux_sym_6129 (c.comb (e k)) (c.comb a) := by
  simp only [c.aux_sym_6209, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem aux_lem_3221 {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : AuxNs3236 X κ fun k l => aux_sym_6129 (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  have aux_sym_1264 : ∀ a b : κ → ℝ≥0, c.comb (∑ k, (a + b) k • e k : ι → ℝ≥0) = c.comb (∑ k, a k • e k : ι → ℝ≥0) ⊞ c.comb (∑ k, b k • e k : ι → ℝ≥0) := by
    intro a b
    rw [← c.aux_sym_10549]
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have aux_sym_2955 : ∀ (t : ℝ≥0) (a : κ → ℝ≥0), c.comb (∑ k, (t • a) k • e k : ι → ℝ≥0) = t • c.comb (∑ k, a k • e k : ι → ℝ≥0) := by
    intro t a
    rw [← c.aux_sym_9718]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hip : ∀ a b : κ → ℝ≥0, aux_sym_6129 (c.comb (∑ k, a k • e k : ι → ℝ≥0)) (c.comb (∑ k, b k • e k : ι → ℝ≥0)) =
      ∑ k, ∑ l, (a k : ℝ) * aux_sym_6129 (c.comb (e k)) (c.comb (e l)) * b l := by
    intro a b
    rw [c.sum_eq_of_nnreal_lem_6]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [AuxNs4291.aux_sym_876, c.sum_eq_of_nnreal_lem_6, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [AuxNs4291.aux_sym_876]
    ring
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k : ι → ℝ≥0), aux_sym_1264, aux_sym_2955, hip⟩, fun _ => rfl, fun k => ?_⟩
  simp [Pi.single_apply]
end AuxNs3236

end aux_sym_4249.AuxNs1028
