module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart12

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ConvexMeasureNs1534
variable {P : Type}

theorem convex_measure_eq_lem_4470 (F : LogPlacedTensorCost P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.tensor_liouville_le_lem_212 x y w
  have h2 := F.tensor_liouville_le_lem_212 y x w
  rw [F.log_card_ne_zero_lem y x] at h2
  linarith

theorem convex_measure_eq_zero_lem_1036 (F : LogPlacedTensorCost P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.log_card_ne_zero_lem w x, F.log_card_ne_zero_lem w y, convex_measure_eq_lem_4470 F h]

theorem abs_eq_zero_lem_324 (F : LogPlacedTensorCost P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem convex_measure_le_lem_342 (F : LogPlacedTensorCost P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.tensor_liouville_eq_zero_lem_14 x y) hb two_ne_zero).1 h

theorem convex_measure_le_lem_946 (F : LogPlacedTensorCost P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have core_arithmetic_mem_lem_832 := F.combinatoricsGraphDef_36 hr h₁ h₂ z
  have t1 := F.tensor_liouville_le_lem_212 x v z
  have t2 := F.tensor_liouville_le_lem_212 v x z
  rw [F.log_card_ne_zero_lem v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine convex_measure_le_lem_342 F (add_nonneg (mul_nonneg h0 (F.tensor_liouville_eq_zero_lem_14 ..)) (mul_nonneg hr.1 (F.tensor_liouville_eq_zero_lem_14 ..))) ?_
  nlinarith

variable (G : ConvexMeasureNs1390 P)

theorem convex_measure_mem_lem_72 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.polynomial_rings_eq_lem_2166 p q r) = r * G.d p q :=
  (G.prop_fld_1826 p q r hr).1

theorem convex_measure_eq_zero_lem_756 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.polynomial_rings_eq_lem_2166 p q r) q = (1 - r) * G.d p q :=
  (G.prop_fld_1826 p q r hr).2

theorem convex_measure_eq_lem_1182 (p q : P) : G.d (G.polynomial_rings_eq_lem_2166 p q 0) p = 0 := by
  rw [G.log_card_ne_zero_lem, convex_measure_mem_lem_72 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem convex_measure_le_lem_1500 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.polynomial_rings_eq_lem_2166 p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.combinatoricsGraphDef_36 hr (convex_measure_mem_lem_72 G p q hr) (convex_measure_eq_zero_lem_756 G p q hr) z

theorem convex_measure_eq_zero_lem_222 {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.polynomial_rings_eq_lem_2166 p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_1500 G p q hr c
  rw [G.log_card_ne_zero_lem q c] at core_arithmetic_mem_lem_832
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 ..) h₂ 2) hr.1
  rw [G.log_card_ne_zero_lem]
  exact abs_eq_zero_lem_324 _ (by nlinarith)

theorem abs_eq_lem_808 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 p q r) (G.polynomial_rings_eq_lem_2166 p q s) = |r - s| * G.d p q := by
  have hD := G.tensor_liouville_eq_zero_lem_14 p q
  refine le_antisymm (convex_measure_le_lem_342 _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have core_arithmetic_mem_lem_832 := convex_measure_le_lem_1500 G p q hr (G.polynomial_rings_eq_lem_2166 p q s)
    rw [convex_measure_mem_lem_72 G p q hs, G.log_card_ne_zero_lem q, convex_measure_eq_zero_lem_756 G p q hs] at core_arithmetic_mem_lem_832
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.tensor_liouville_le_lem_212 p (G.polynomial_rings_eq_lem_2166 p q r) (G.polynomial_rings_eq_lem_2166 p q s)
    have t2 := G.tensor_liouville_le_lem_212 p (G.polynomial_rings_eq_lem_2166 p q s) (G.polynomial_rings_eq_lem_2166 p q r)
    rw [convex_measure_mem_lem_72 G p q hs, convex_measure_mem_lem_72 G p q hr] at t1 t2
    rw [G.log_card_ne_zero_lem (G.polynomial_rings_eq_lem_2166 p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem convex_measure_le_lem_1156 (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 p q r) (G.polynomial_rings_eq_lem_2166 p q' r) ≤ r * G.d q q' := by
  have h1 := convex_measure_le_lem_1500 G p q hr (G.polynomial_rings_eq_lem_2166 p q' r)
  have h2 := mul_le_mul_of_nonneg_left (convex_measure_le_lem_1500 G p q' hr q) hr.1
  rw [convex_measure_mem_lem_72 G p q' hr, G.log_card_ne_zero_lem q] at h1
  rw [G.log_card_ne_zero_lem q' q] at h2
  exact convex_measure_le_lem_342 _ (mul_nonneg hr.1 (G.tensor_liouville_eq_zero_lem_14 ..)) (by linarith)

theorem convex_measure_le_lem_2652 (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 p q r) (G.polynomial_rings_eq_lem_2166 p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := convex_measure_le_lem_1500 G p q hr (G.polynomial_rings_eq_lem_2166 p' q r)
  have h2 := mul_le_mul_of_nonneg_left (convex_measure_le_lem_1500 G p' q hr p) h0
  rw [G.log_card_ne_zero_lem q, convex_measure_eq_zero_lem_756 G p' q hr, G.log_card_ne_zero_lem p] at h1
  rw [G.log_card_ne_zero_lem p' p, G.log_card_ne_zero_lem q p] at h2
  exact convex_measure_le_lem_342 _ (mul_nonneg h0 (G.tensor_liouville_eq_zero_lem_14 ..)) (by linarith)

theorem convex_measure_le_lem_2248 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 p q r) (G.polynomial_rings_eq_lem_2166 p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.tensor_liouville_le_lem_212 (G.polynomial_rings_eq_lem_2166 p q r) (G.polynomial_rings_eq_lem_2166 p q' r) (G.polynomial_rings_eq_lem_2166 p' q' r)
  linarith [convex_measure_le_lem_1156 G p q q' hr, convex_measure_le_lem_2652 G p p' q' hr]

theorem diff_convex_exists_lem (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.log_card_ne_zero_lem q, G.log_card_ne_zero_lem q, G.log_card_ne_zero_lem q]
  refine convex_measure_le_lem_946 _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [abs_eq_lem_808 G a b hs hm, abs_eq_lem_808 G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [abs_eq_lem_808 G a b hm ht, abs_eq_lem_808 G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem diff_exists_lem_6 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.tensor_liouville_eq_zero_lem_14 a b⟩ (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.tensor_liouville_le_lem_212 q (G.polynomial_rings_eq_lem_2166 a b s) (G.polynomial_rings_eq_lem_2166 a b t)
    have t2 := G.tensor_liouville_le_lem_212 q (G.polynomial_rings_eq_lem_2166 a b t) (G.polynomial_rings_eq_lem_2166 a b s)
    rw [G.log_card_ne_zero_lem (G.polynomial_rings_eq_lem_2166 a b t)] at t2
    rw [abs_eq_lem_808 G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end ConvexMeasureNs1534

end PlacedTensorLiouville
