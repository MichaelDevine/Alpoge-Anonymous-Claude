module

public import Proofs.Convex.ConvexLinearMapTendstoLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type}

theorem aux_eq_lem_9946 (F : AuxStruct18 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  linarith [F.aux_le_lem_7654 x y w, F.aux_le_lem_7654 y x w, F.aux_sym_336 x y]

theorem aux_eq_lem_14948 (F : AuxStruct18 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.aux_sym_336 w x, F.aux_sym_336 w y, aux_eq_lem_9946 F h]

theorem aux_le_lem_798 (F : AuxStruct18 P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) :
    F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.aux_sym_1976 x y) hb two_ne_zero).1 h

theorem aux_le_lem_2196 (F : AuxStruct18 P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.aux_le_lem_7654 x v z
  have h2 := F.aux_le_lem_7654 v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.aux_sym_336 v x, F.aux_sym_1976 x v]
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  refine aux_le_lem_798 F (by nlinarith [F.aux_sym_1976 x z, F.aux_sym_1976 v z, hr.1]) ?_
  nlinarith [F.aux_decl_458 hr h₁ h₂ z, mul_nonneg (mul_nonneg hr.1 hr') (sub_nonneg.2 hab)]

variable (G : AuxNs4435 P)

theorem aux_eq_lem_1807 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d p (G.aux_sym_3431 p q r) = r * G.d p q :=
  (G.d_interpolate_eq p q r hr).1

theorem aux_eq_lem_10724 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) q = (1 - r) * G.d p q :=
  (G.d_interpolate_eq p q r hr).2

theorem aux_lem_4934 (p q : P) : G.d (G.aux_sym_3431 p q 0) p = 0 := by
  rw [G.aux_sym_336, aux_eq_lem_1807 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem aux_le_lem_3701 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.aux_sym_3431 p q r) z ^ 2 ≤
      (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.aux_decl_458 hr (aux_eq_lem_1807 G p q hr) (aux_eq_lem_10724 G p q hr) z

theorem aux_eq_zero_lem_389 {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.aux_sym_3431 p q r) = 0 := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have s₁ := pow_le_pow_left₀ (G.aux_sym_1976 p c) h₁ 2
  have s₂ := pow_le_pow_left₀ (G.aux_sym_1976 c q) h₂ 2
  have h := aux_le_lem_3701 G p q hr c
  rw [G.aux_sym_336 q c] at h
  rw [G.aux_sym_336]
  nlinarith [mul_le_mul_of_nonneg_left s₁ hr', mul_le_mul_of_nonneg_left s₂ hr.1,
    G.aux_sym_1976 (G.aux_sym_3431 p q r) c]

theorem aux_eq_lem_8821 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q s) = |r - s| * G.d p q := by
  have h := aux_le_lem_3701 G p q hr (G.aux_sym_3431 p q s)
  rw [aux_eq_lem_1807 G p q hs, G.aux_sym_336 q, aux_eq_lem_10724 G p q hs] at h
  refine le_antisymm (aux_le_lem_798 _ (mul_nonneg (abs_nonneg _) (G.aux_sym_1976 p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.aux_sym_1976 p q), ← abs_mul, sub_mul,
      ← aux_eq_lem_1807 G p q hr, ← aux_eq_lem_1807 G p q hs]
    have := G.aux_le_lem_7654 p (G.aux_sym_3431 p q s) (G.aux_sym_3431 p q r)
    have := G.aux_le_lem_7654 p (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q s)
    have := G.aux_sym_336 (G.aux_sym_3431 p q s) (G.aux_sym_3431 p q r)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem aux_le_lem_2804 (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q' r) ≤ r * G.d q q' := by
  have h₁ := aux_le_lem_3701 G p q hr (G.aux_sym_3431 p q' r)
  have h₂ := aux_le_lem_3701 G p q' hr q
  rw [aux_eq_lem_1807 G p q' hr, G.aux_sym_336 q] at h₁
  rw [G.aux_sym_336 q' q] at h₂
  refine aux_le_lem_798 _ (mul_nonneg hr.1 (G.aux_sym_1976 q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

theorem aux_le_lem_6596 (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p' q r) ≤ (1 - r) * G.d p p' := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h₁ := aux_le_lem_3701 G p q hr (G.aux_sym_3431 p' q r)
  have h₂ := aux_le_lem_3701 G p' q hr p
  rw [G.aux_sym_336 q, aux_eq_lem_10724 G p' q hr, G.aux_sym_336 p] at h₁
  rw [G.aux_sym_336 p' p, G.aux_sym_336 q p] at h₂
  refine aux_le_lem_798 _ (mul_nonneg hr' (G.aux_sym_1976 p p')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr']

theorem aux_le_lem_5548 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 p q r) (G.aux_sym_3431 p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  linarith [G.aux_le_lem_7654 (G.aux_sym_3431 p q r) (G.aux_sym_3431 p q' r) (G.aux_sym_3431 p' q' r), aux_le_lem_2804 G p q q' hr,
    aux_le_lem_6596 G p p' q' hr]

theorem convex_lem_9 (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.aux_sym_3431 a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  have h := aux_le_lem_2196 G.toAuxStruct18 (x := G.aux_sym_3431 a b x) (v := G.aux_sym_3431 a b y)
    (c := G.aux_sym_3431 a b ((1 - β) * x + β * y)) ⟨hβ, by linarith⟩ ?_ ?_ q
  · rwa [G.aux_sym_336 q, G.aux_sym_336 q, G.aux_sym_336 q]
  · rw [aux_eq_lem_8821 G a b hx ht, aux_eq_lem_8821 G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [aux_eq_lem_8821 G a b ht hy, aux_eq_lem_8821 G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

theorem deriv_mem_lem_3 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.aux_sym_3431 a b s)) r := by
  have hI : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hL : LipschitzOnWith ⟨G.d a b, G.aux_sym_1976 a b⟩ (fun s => G.d q (G.aux_sym_3431 a b s))
      (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ G.d a b * |s - t|
    rw [mul_comm, ← aux_eq_lem_8821 G a b (hI hs) (hI ht)]
    have := G.aux_le_lem_7654 q (G.aux_sym_3431 a b t) (G.aux_sym_3431 a b s)
    have := G.aux_le_lem_7654 q (G.aux_sym_3431 a b s) (G.aux_sym_3431 a b t)
    have := G.aux_sym_336 (G.aux_sym_3431 a b t) (G.aux_sym_3431 a b s)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h] : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end AuxNs4797

end aux_sym_4249
