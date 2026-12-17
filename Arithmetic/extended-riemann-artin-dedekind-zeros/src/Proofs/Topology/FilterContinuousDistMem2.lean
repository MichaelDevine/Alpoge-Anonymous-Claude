module

public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020.AuxNs3948
open AuxNs355

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_lem_11376 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

private lemma nnreal_eq_lem_3 (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • aux_sym_3431 x y (1 / 2) := rfl

theorem aux_sym_7494 (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (aux_eq_lem_957 x y)

theorem aux_lem_27896 (z x y : X) : aux_sym_6129 z x + aux_sym_6129 z y ≤ aux_sym_6129 z (x ⊞₂ y) := by
  have := aux_lem_5031 z x y (1 / 2) aux_lem_11376
  rw [nnreal_eq_lem_3, eq_of_nnreal_lem_359]; push_cast; linarith

theorem aux_eq_lem_15214 (x y : X) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 + 2 * aux_sym_6129 x y := by
  rw [nnreal_eq_lem_3, aux_eq_lem_14871, mul_pow, aux_lem_2322 x y aux_lem_11376]; push_cast; ring

theorem dist_lem_19 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := dist_le_lem_92 x y x' y' aux_lem_11376
  rw [nnreal_eq_lem_3, nnreal_eq_lem_3, aux_sym_10020.aux_sym_9889]; push_cast; linarith

theorem aux_eq_lem_5545 (x y : X) : aux_sym_6129 x (x ⊞₂ y) = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  have e := dist_lem x (aux_sym_3431 x y (1 / 2))
  rw [dist_eq_lem_81 x y aux_lem_11376] at e
  rw [nnreal_eq_lem_3, eq_of_nnreal_lem_359]; push_cast
  linarith [aux_lem_2322 x y aux_lem_11376, dist_lem x y]

theorem dist_eq_lem_127 (x y : X) : dist x (x ⊞₂ y) = aux_sym_2804 y := by
  have e := dist_lem x (x ⊞₂ y)
  rw [aux_eq_lem_15214, aux_eq_lem_5545] at e
  exact (sq_eq_sq₀ dist_nonneg (aux_sym_6881 y)).1 (by linarith)

theorem dist_le_lem_38 (x x' y y' : X) :
    aux_sym_6129 x y - aux_sym_6129 x' y - aux_sym_6129 x y' + aux_sym_6129 x' y' ≤ dist x x' * dist y y' := by
  linarith [AuxNs355.aux_sym_1413 x x' y y', dist_lem x y, dist_lem x' y, dist_lem x y',
    dist_lem x' y']

theorem continuous_lem_69 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [dist_lem_19 p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem aux_eq_lem_2126 {w x y : X} (h : aux_sym_2804 w ^ 2 ≤ aux_sym_2804 (x ⊞₂ y) ^ 2)
    (h' : aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ aux_sym_6129 w x + aux_sym_6129 w y) :
    w = x ⊞₂ y :=
  aux_eq_lem_10541 (by linarith [aux_lem_27896 w x y])

theorem aux_eq_lem_16131 {w x y : X} (h : aux_sym_2804 w ≤ aux_sym_2804 (x ⊞₂ y))
    (h' : aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ aux_sym_6129 w x + aux_sym_6129 w y) : w = x ⊞₂ y :=
  aux_eq_lem_2126 (pow_le_pow_left₀ (aux_sym_6881 w) h 2) h'

theorem aux_sym_7451 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [nnreal_eq_lem_3, nnreal_eq_lem_3, ← AuxNs3948.aux_eq_lem_12994 a x y aux_lem_11376, smul_smul, smul_smul, mul_comm]

theorem aux_sym_2792 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  have h := eq_of_nnreal_lem_254 x (a := a) (b := b) (c := (a + b) / 2) aux_lem_11376 (by push_cast; ring)
  rw [nnreal_eq_lem_3, h, smul_smul]
  congr 1; ext; push_cast; ring

theorem aux_sym_4274 (x : X) : x ⊞₂ 0 = x := by
  have := aux_sym_2792 (1 : ℝ≥0) 0 x
  rwa [one_smul, aux_sym_10020.zero_smul', add_zero, one_smul] at this

theorem aux_eq_lem_15348 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    aux_sym_3431 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := aux_lem_27896 x (a • x) (b • y)
  have hy := aux_lem_27896 y (a • x) (b • y)
  have hp := aux_eq_lem_15214 (a • x) (b • y)
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_2604, ha, hb] at hx
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_2604, aux_sym_876 y x, ha, hb] at hy
  rw [aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_3973, ha, hb] at hp
  apply aux_eq_lem_10541
  rw [aux_lem_2322 x y ht, hp, aux_sym_876 (aux_sym_3431 x y t)]
  have hg := aux_lem_5031 (a • x ⊞₂ b • y) x y t ht
  rw [aux_sym_876 _ x, aux_sym_876 _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

theorem eq_of_nnreal_lem_143 (V x : X) (s : ℝ≥0) : aux_sym_6129 V (x ⊞₂ s • V) = aux_sym_6129 V x + s * aux_sym_2804 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [aux_sym_10020.zero_smul', aux_sym_4274]
  have h := aux_eq_lem_5545 (s • V) x
  rw [aux_sym_7494 (s • V) x, aux_sym_1725, aux_sym_1725, aux_eq_lem_14871] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linear_combination h

theorem eq_of_nnreal_lem_413 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := aux_lem_27896 x (x ⊞₂ s • V) (r • V)
  rw [aux_eq_lem_5545, aux_sym_876 x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply aux_eq_lem_2126 <;>
    simp only [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 _ V, eq_of_nnreal_lem_143] at h ⊢ <;>
    push_cast <;> linarith

theorem dist_nnreal_lem_4 (V x y : X) :
    Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simp only
  rw [← eq_of_nnreal_lem_413, ← eq_of_nnreal_lem_413]
  simpa using dist_lem_19 (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem finset_sum_le_lem_19 (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, aux_sym_6129 z (x i) ≤ aux_sym_6129 z (aux_sym_5842 x n) := by
  induction n with
  | zero => simp [aux_sym_10020.aux_sym_5842, aux_eq_zero_lem_235]
  | succ n ih =>
    rw [Finset.sum_range_succ, aux_sym_10020.aux_sym_5842]
    linarith [aux_lem_27896 z (aux_sym_5842 x n) (x n)]

theorem nnreal_eq_lem_61 (x : ℕ → X) (n : ℕ) :
    auxDef_12919 x n = ((n : ℝ≥0) + 1)⁻¹ • aux_sym_5842 x (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
    show x 0 = (0 : X) ⊞₂ x 0
    rw [aux_sym_7494, aux_sym_4274]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [AuxNs355.auxDef_12919, ih, aux_eq_lem_15348 _ _ hτ, smul_smul, e1, e2, ← aux_sym_7451]
    rfl

section Flat
variable {K : Set X} {x y z : X}

theorem aux_eq_lem_13955 (h : AuxNs938 K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, aux_sym_6129 c (x ⊞₂ y ⊞₂ z) = aux_sym_6129 c (x ⊞₂ (y ⊞₂ z)) := fun c hc => by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [aux_sym_2604] at h1
  rw [aux_sym_2604, aux_sym_876] at h2
  exact aux_eq_lem_10541 (by linarith)

end Flat

end aux_sym_4249.aux_sym_10020.AuxNs3948
