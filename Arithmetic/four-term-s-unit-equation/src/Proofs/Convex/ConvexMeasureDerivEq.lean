module

public import Proofs.Convex.ConvexTendstoNhdsLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type}

theorem aux_eq_lem_9946 (F : AuxStruct18 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.aux_le_lem_7654 x y w
  have h2 := F.aux_le_lem_7654 y x w
  rw [F.aux_sym_336 y x] at h2
  linarith

theorem aux_eq_lem_14948 (F : AuxStruct18 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.aux_sym_336 w x, F.aux_sym_336 w y, aux_eq_lem_9946 F h]

theorem aux_eq_zero_lem_1475 (F : AuxStruct18 P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem aux_le_lem_798 (F : AuxStruct18 P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.aux_sym_1976 x y) hb two_ne_zero).1 h

theorem aux_le_lem_2196 (F : AuxStruct18 P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have aux_sym_7077 := F.aux_decl_458 hr h₁ h₂ z
  have t1 := F.aux_le_lem_7654 x v z
  have t2 := F.aux_le_lem_7654 v x z
  rw [F.aux_sym_336 v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine aux_le_lem_798 F (add_nonneg (mul_nonneg h0 (F.aux_sym_1976 ..)) (mul_nonneg hr.1 (F.aux_sym_1976 ..))) ?_
  nlinarith

variable (G : AuxNs4435 P)

theorem aux_eq_lem_1807 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.aux_sym_3431 p q r) = r * G.d p q :=
  (G.d_interpolate_eq p q r hr).1

theorem aux_eq_lem_10724 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.aux_sym_3431 p q r) q = (1 - r) * G.d p q :=
  (G.d_interpolate_eq p q r hr).2

theorem aux_lem_4934 (p q : P) : G.d (G.aux_sym_3431 p q 0) p = 0 := by
  rw [G.aux_sym_336, aux_eq_lem_1807 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem aux_le_lem_3701 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.aux_sym_3431 p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.aux_decl_458 hr (aux_eq_lem_1807 G p q hr) (aux_eq_lem_10724 G p q hr) z

theorem aux_eq_zero_lem_389 {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.aux_sym_3431 p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have aux_sym_7077 := aux_le_lem_3701 G p q hr c
  rw [G.aux_sym_336 q c] at aux_sym_7077
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.aux_sym_1976 ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.aux_sym_1976 ..) h₂ 2) hr.1
  rw [G.aux_sym_336]
  exact aux_eq_zero_lem_1475 _ (by nlinarith)

theorem aux_eq_lem_8821 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q s) = |r - s| * G.d p q := by
  have hD := G.aux_sym_1976 p q
  refine le_antisymm (aux_le_lem_798 _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have aux_sym_7077 := aux_le_lem_3701 G p q hr (G.aux_sym_3431 p q s)
    rw [aux_eq_lem_1807 G p q hs, G.aux_sym_336 q, aux_eq_lem_10724 G p q hs] at aux_sym_7077
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.aux_le_lem_7654 p (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q s)
    have t2 := G.aux_le_lem_7654 p (G.aux_sym_3431 p q s) (G.aux_sym_3431 p q r)
    rw [aux_eq_lem_1807 G p q hs, aux_eq_lem_1807 G p q hr] at t1 t2
    rw [G.aux_sym_336 (G.aux_sym_3431 p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem aux_le_lem_2804 (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q' r) ≤ r * G.d q q' := by
  have h1 := aux_le_lem_3701 G p q hr (G.aux_sym_3431 p q' r)
  have h2 := mul_le_mul_of_nonneg_left (aux_le_lem_3701 G p q' hr q) hr.1
  rw [aux_eq_lem_1807 G p q' hr, G.aux_sym_336 q] at h1
  rw [G.aux_sym_336 q' q] at h2
  exact aux_le_lem_798 _ (mul_nonneg hr.1 (G.aux_sym_1976 ..)) (by linarith)

theorem aux_le_lem_6596 (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := aux_le_lem_3701 G p q hr (G.aux_sym_3431 p' q r)
  have h2 := mul_le_mul_of_nonneg_left (aux_le_lem_3701 G p' q hr p) h0
  rw [G.aux_sym_336 q, aux_eq_lem_10724 G p' q hr, G.aux_sym_336 p] at h1
  rw [G.aux_sym_336 p' p, G.aux_sym_336 q p] at h2
  exact aux_le_lem_798 _ (mul_nonneg h0 (G.aux_sym_1976 ..)) (by linarith)

theorem aux_le_lem_5548 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.aux_le_lem_7654 (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q' r) (G.aux_sym_3431 p' q' r)
  linarith [aux_le_lem_2804 G p q q' hr, aux_le_lem_6596 G p p' q' hr]

theorem convex_lem_9 (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.aux_sym_3431 a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.aux_sym_336 q, G.aux_sym_336 q, G.aux_sym_336 q]
  refine aux_le_lem_2196 _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [aux_eq_lem_8821 G a b hs hm, aux_eq_lem_8821 G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [aux_eq_lem_8821 G a b hm ht, aux_eq_lem_8821 G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem deriv_mem_lem_3 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.aux_sym_3431 a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.aux_sym_1976 a b⟩ (fun s => G.d q (G.aux_sym_3431 a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.aux_le_lem_7654 q (G.aux_sym_3431 a b s) (G.aux_sym_3431 a b t)
    have t2 := G.aux_le_lem_7654 q (G.aux_sym_3431 a b t) (G.aux_sym_3431 a b s)
    rw [G.aux_sym_336 (G.aux_sym_3431 a b t)] at t2
    rw [aux_eq_lem_8821 G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end AuxNs4797

end aux_sym_4249
