module

public import Proofs.Topology.FilterContinuousDistEqZero

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020.AuxNs3948
open AuxNs355

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_lem_11376 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem aux_sym_7494 (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, aux_eq_lem_957]

theorem aux_lem_27896 (z x y : X) : aux_sym_6129 z x + aux_sym_6129 z y ≤ aux_sym_6129 z (x ⊞₂ y) := by
  have h := aux_lem_5031 z x y _ aux_lem_11376
  rw [box, eq_of_nnreal_lem_359, mid, NNReal.coe_ofNat]
  linarith

theorem aux_eq_lem_15214 (x y : X) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 + 2 * aux_sym_6129 x y := by
  rw [box, aux_eq_lem_14871, mul_pow, mid, aux_lem_2322 x y aux_lem_11376, NNReal.coe_ofNat]; ring

theorem dist_lem_19 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_le_lem_92 x y x' y' aux_lem_11376
  rw [box, box, aux_sym_9889, mid, mid, NNReal.coe_ofNat]
  linarith

theorem aux_eq_lem_5545 (x y : X) : aux_sym_6129 x (x ⊞₂ y) = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  have h := dist_lem x (aux_sym_3431 x y (1 / 2))
  rw [dist_eq_lem_81 x y aux_lem_11376, mul_pow, dist_lem x y, aux_lem_2322 x y aux_lem_11376] at h
  rw [box, eq_of_nnreal_lem_359, mid, NNReal.coe_ofNat]
  linarith

theorem dist_eq_lem_127 (x y : X) : dist x (x ⊞₂ y) = aux_sym_2804 y := by
  rw [← pow_left_inj₀ dist_nonneg (aux_sym_6881 y) two_ne_zero, dist_lem, aux_eq_lem_5545, aux_eq_lem_15214]; ring

theorem dist_le_lem_38 (x x' y y' : X) : aux_sym_6129 x y - aux_sym_6129 x' y - aux_sym_6129 x y' + aux_sym_6129 x' y' ≤ dist x x' * dist y y' := by
  have h := aux_sym_1413 x x' y y'
  simp only [dist_lem] at h
  linarith

theorem continuous_lem_69 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (dist_lem_19 _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem aux_eq_lem_16131 {w x y : X} (h : aux_sym_2804 w ≤ aux_sym_2804 (x ⊞₂ y)) (h' : aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ aux_sym_6129 w x + aux_sym_6129 w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (aux_sym_6881 w) h 2
  have h₂ := aux_lem_27896 w x y
  exact aux_eq_lem_10541 (by linarith)

theorem aux_eq_lem_2126 {w x y : X} (h : aux_sym_2804 w ^ 2 ≤ aux_sym_2804 (x ⊞₂ y) ^ 2) (h' : aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ aux_sym_6129 w x + aux_sym_6129 w y) :
    w = x ⊞₂ y := aux_eq_lem_16131 (le_of_sq_le_sq h (aux_sym_6881 _)) h'

theorem aux_sym_7451 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← aux_eq_lem_12994 a x y aux_lem_11376, ← mul_smul, ← mul_smul, mul_comm]

theorem aux_sym_2792 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, eq_of_nnreal_lem_254 x (c := (a + b) / 2) aux_lem_11376 (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem aux_sym_4274 (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using aux_sym_2792 1 0 x

theorem aux_eq_lem_15348 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    aux_sym_3431 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : aux_sym_2804 ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * aux_sym_2804 x ^ 2 + t ^ 2 * aux_sym_2804 y ^ 2 + 2 * t * (1 - t) * aux_sym_6129 x y := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_3973, h₁, h₂]; ring
  refine aux_eq_lem_2126 (by rw [hn, aux_lem_2322 x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (aux_lem_5031 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (aux_lem_5031 y x y t ht) ht.1
  rw [aux_sym_2604] at hx hy
  rw [aux_sym_876 y x] at hy
  rw [hn, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h₁, h₂, aux_sym_876 (aux_sym_3431 x y t) x, aux_sym_876 (aux_sym_3431 x y t) y]
  linarith

theorem eq_of_nnreal_lem_143 (V x : X) (s : ℝ≥0) : aux_sym_6129 V (x ⊞₂ s • V) = aux_sym_6129 V x + s * aux_sym_2804 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', aux_sym_4274]
  have h := aux_eq_lem_5545 (s • V) x
  rw [aux_sym_7494, aux_sym_1725, aux_sym_1725, aux_eq_lem_14871] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem eq_of_nnreal_lem_413 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : aux_sym_2804 (x ⊞₂ (s + r) • V) ^ 2 = aux_sym_2804 x ^ 2 + (s + r) ^ 2 * aux_sym_2804 V ^ 2 + 2 * (s + r) * aux_sym_6129 V x := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 x, NNReal.coe_add]; ring
  refine aux_eq_lem_2126 (le_of_eq ?_) ?_
  · rw [hn, aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_14871, aux_eq_lem_14871, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_876 _ V, aux_sym_876 _ V,
      eq_of_nnreal_lem_143]
    ring
  · have hx := aux_lem_27896 x (x ⊞₂ s • V) (r • V)
    rw [aux_eq_lem_5545, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_876 x V] at hx
    rw [hn, eq_of_nnreal_lem_359, aux_sym_876 (_ ⊞₂ _) x, aux_sym_876 (_ ⊞₂ _) V, eq_of_nnreal_lem_143, eq_of_nnreal_lem_143, NNReal.coe_add]
    linarith

theorem dist_nnreal_lem_4 (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [eq_of_nnreal_lem_413, dist_self, add_zero] using dist_lem_19 (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem finset_sum_le_lem_19 (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, aux_sym_6129 z (x i) ≤ aux_sym_6129 z (aux_sym_5842 x n) := by
  induction n with
  | zero => simp [aux_sym_5842, aux_eq_zero_lem_235]
  | succ n ih =>
    rw [Finset.sum_range_succ, aux_sym_5842]
    exact (add_le_add_left ih _).trans (aux_lem_27896 _ _ _)

theorem nnreal_eq_lem_61 (x : ℕ → X) (n : ℕ) : auxDef_12919 x n = ((n : ℝ≥0) + 1)⁻¹ • aux_sym_5842 x (n + 1) := by
  induction n with
  | zero => simp [auxDef_12919, aux_sym_5842, aux_sym_7494 (0 : X), aux_sym_4274]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [auxDef_12919, aux_eq_lem_15348 _ _ ht, ih, ← mul_smul, h₁, h₂, ← aux_sym_7451, aux_sym_5842.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem aux_eq_lem_13955 (h : AuxNs938 K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : aux_sym_2804 (x ⊞₂ y ⊞₂ z) ^ 2 = aux_sym_2804 (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_876 _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      aux_sym_876 z x, aux_sym_876 z y]
    ring
  refine aux_eq_lem_2126 hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, aux_sym_2604]

end Flat

end aux_sym_4249.aux_sym_10020.AuxNs3948
