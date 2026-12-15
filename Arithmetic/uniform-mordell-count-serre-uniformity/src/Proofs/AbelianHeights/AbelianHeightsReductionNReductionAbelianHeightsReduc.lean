module

public import Proofs.AbelianHeights.CorollariesAbelianHeights486

@[expose] public section

namespace Corollaries.AbelianHeightsReductionNs

open PowerSeries WeierstrassCurve

section Reduction

variable {K : Type} [Field K]

def AbelianHeightsReductionNs4 (a : LaurentSeries K) (c : K) : Prop :=
  ∃ F : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K F = a ∧ constantCoeff F = c

lemma abelian_heights_eq_lem_1740 : AbelianHeightsReductionNs4 (0 : LaurentSeries K) 0 :=
  ⟨0, map_zero _, map_zero _⟩

lemma abelian_heights_eq_lem_3068 (n : ℕ) : AbelianHeightsReductionNs4 (n : LaurentSeries K) (n : K) :=
  ⟨n, map_natCast _ n, map_natCast _ n⟩

lemma AbelianHeightsReductionNs4.add {a b : LaurentSeries K} {c d : K} (ha : AbelianHeightsReductionNs4 a c)
    (hb : AbelianHeightsReductionNs4 b d) : AbelianHeightsReductionNs4 (a + b) (c + d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F + G, map_add _ _ _, map_add _ _ _⟩

lemma AbelianHeightsReductionNs4.mvpoly_poly_eq_lem_14 {a : LaurentSeries K} {c : K} (ha : AbelianHeightsReductionNs4 a c) :
    AbelianHeightsReductionNs4 (-a) (-c) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨-F, map_neg _ _, map_neg _ _⟩

lemma AbelianHeightsReductionNs4.core_arithmetic_prop_lem_12 {a b : LaurentSeries K} {c d : K} (ha : AbelianHeightsReductionNs4 a c)
    (hb : AbelianHeightsReductionNs4 b d) : AbelianHeightsReductionNs4 (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hb.mvpoly_poly_eq_lem_14

lemma AbelianHeightsReductionNs4.mul {a b : LaurentSeries K} {c d : K} (ha : AbelianHeightsReductionNs4 a c)
    (hb : AbelianHeightsReductionNs4 b d) : AbelianHeightsReductionNs4 (a * b) (c * d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F * G, map_mul _ _ _, map_mul _ _ _⟩

lemma AbelianHeightsReductionNs4.pow {a : LaurentSeries K} {c : K} (ha : AbelianHeightsReductionNs4 a c) (n : ℕ) :
    AbelianHeightsReductionNs4 (a ^ n) (c ^ n) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨F ^ n, map_pow _ _ _, map_pow _ _ _⟩

lemma AbelianHeightsReductionNs4.core_arithmetic_eq_lem_300 {a b : LaurentSeries K} {c d : K} (ha : AbelianHeightsReductionNs4 a c)
    (hb : AbelianHeightsReductionNs4 b d) (hd : d ≠ 0) : AbelianHeightsReductionNs4 (a / b) (c / d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  refine ⟨F * G⁻¹, ?_, by rw [map_mul, constantCoeff_inv, div_eq_mul_inv]⟩
  have h1 : HahnSeries.ofPowerSeries ℤ K G * HahnSeries.ofPowerSeries ℤ K G⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel G hd, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma AbelianHeightsReductionNs4.convex_measure_mem_lem_14 {a : LaurentSeries K} {c d : K} (hc : AbelianHeightsReductionNs4 a c)
    (hd : AbelianHeightsReductionNs4 a d) : c = d := by
  obtain ⟨F, rfl, rfl⟩ := hc
  obtain ⟨G, hG, rfl⟩ := hd
  rw [HahnSeries.ofPowerSeries_injective hG]

lemma AbelianHeightsReductionNs4.matrix_linear_ne_zero_lem_18 {a : LaurentSeries K} {c : K} (h : AbelianHeightsReductionNs4 a c)
    (hc : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hc (abelian_heights_eq_lem_1740.convex_measure_mem_lem_14 h).symm

def AbelianHeightsReductionNs2 (n : ℤ) (a : LaurentSeries K) : Prop :=
  (n : WithTop ℤ) ≤ a.orderTop

lemma AbelianHeightsReductionNs2.add {n : ℤ} {a b : LaurentSeries K} (ha : AbelianHeightsReductionNs2 n a)
    (hb : AbelianHeightsReductionNs2 n b) : AbelianHeightsReductionNs2 n (a + b) :=
  (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

lemma AbelianHeightsReductionNs2.mvpoly_poly_eq_lem_14 {n : ℤ} {a : LaurentSeries K} (ha : AbelianHeightsReductionNs2 n a) :
    AbelianHeightsReductionNs2 n (-a) := by
  unfold AbelianHeightsReductionNs2
  rwa [HahnSeries.orderTop_neg]

lemma AbelianHeightsReductionNs2.core_arithmetic_prop_lem_12 {n : ℤ} {a b : LaurentSeries K} (ha : AbelianHeightsReductionNs2 n a)
    (hb : AbelianHeightsReductionNs2 n b) : AbelianHeightsReductionNs2 n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.mvpoly_poly_eq_lem_14

lemma AbelianHeightsReductionNs2.mul {n m : ℤ} {a b : LaurentSeries K} (ha : AbelianHeightsReductionNs2 n a)
    (hb : AbelianHeightsReductionNs2 m b) : AbelianHeightsReductionNs2 (n + m) (a * b) := by
  unfold AbelianHeightsReductionNs2
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add ha hb

lemma AbelianHeightsReductionNs2.mono {n m : ℤ} {a : LaurentSeries K} (ha : AbelianHeightsReductionNs2 n a)
    (h : m ≤ n) : AbelianHeightsReductionNs2 m a :=
  (WithTop.coe_le_coe.2 h).trans ha

lemma AbelianHeightsReductionNs2.witt_subspace_eq_zero_lem_10 {n m : ℤ} {a : LaurentSeries K}
    (ha : AbelianHeightsReductionNs2 n a) (h : m < n) : a.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le ha)

lemma abelian_heights_not_of_coeff_lem {n m : ℤ} {a : LaurentSeries K} (h : a.coeff m ≠ 0)
    (hm : m < n) : ¬ AbelianHeightsReductionNs2 n a :=
  fun ha => h (ha.witt_subspace_eq_zero_lem_10 hm)

lemma abelian_heights_eq_of_coeff_lem_2 {n : ℤ} {a : LaurentSeries K} (ha : AbelianHeightsReductionNs2 n a)
    (h : a.coeff n ≠ 0) : a.orderTop = n :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h) ha

lemma abelian_heights_eq_lem_3044 {a : LaurentSeries K} (ha : a ≠ 0) :
    ∃ o : ℤ, a.orderTop = o :=
  ⟨a.order, (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm⟩

lemma abelian_heights_eq_lem_2494 {a : LaurentSeries K} {o : ℤ} (h : a.orderTop = o) :
    a⁻¹.orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨s, hs⟩ := abelian_heights_eq_lem_3044 (inv_ne_zero ha)
  have hm := HahnSeries.orderTop_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, HahnSeries.orderTop_one, h, hs, ← WithTop.coe_add] at hm
  have hs' : o + s = 0 := by exact_mod_cast hm.symm
  rw [hs, WithTop.coe_inj]
  omega

lemma AbelianHeightsReductionNs4.abelian_heights_prop_lem_162 {a : LaurentSeries K} {c : K} (h : AbelianHeightsReductionNs4 a c) :
    AbelianHeightsReductionNs2 0 a := by
  obtain ⟨F, rfl, -⟩ := h
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  simp [PowerSeries.coeff_coe, WithTop.coe_lt_coe.1 hj]

lemma coeff_prop_lem_2 {a : LaurentSeries K} (h : AbelianHeightsReductionNs2 0 a) :
    AbelianHeightsReductionNs4 a (a.coeff 0) := by
  have core_arithmetic_eq_lem_15176 : Valued.v a ≤ WithZero.exp (-(0 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => h.witt_subspace_eq_zero_lem_10 hn
  rw [neg_zero, WithZero.exp_zero] at core_arithmetic_eq_lem_15176
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K a).1 core_arithmetic_eq_lem_15176
  refine ⟨F, hF, ?_⟩
  rw [← hF, PowerSeries.coeff_coe]
  simp

lemma AbelianHeightsReductionNs4.coeff {a : LaurentSeries K} {c : K} (h : AbelianHeightsReductionNs4 a c) :
    a.coeff 0 = c :=
  (coeff_prop_lem_2 h.abelian_heights_prop_lem_162).convex_measure_mem_lem_14 h

lemma abelian_heights_prop_lem_136 {a : LaurentSeries K}
    (h : AbelianHeightsReductionNs2 1 a) : AbelianHeightsReductionNs4 a 0 := by
  have h0 := coeff_prop_lem_2 (h.mono zero_le_one)
  rwa [h.witt_subspace_eq_zero_lem_10 zero_lt_one] at h0

lemma AbelianHeightsReductionNs4.abelian_heights_prop_lem_304 {a : LaurentSeries K} (h : AbelianHeightsReductionNs4 a 0) :
    AbelianHeightsReductionNs2 1 a := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · exact h.abelian_heights_prop_lem_162.witt_subspace_eq_zero_lem_10 hj0
  · exact h.coeff

lemma abelian_heights_not_lem {n d s : LaurentSeries K} {c e : K}
    (combinatoricsGraphDef_88 : AbelianHeightsReductionNs4 n c) (hc : c ≠ 0) (matrix_linear_exists_lem_470 : AbelianHeightsReductionNs4 d 0) (hd : d ≠ 0)
    (matrixLinearDef_666 : AbelianHeightsReductionNs4 s e) : ¬ AbelianHeightsReductionNs2 0 ((n / d) ^ 2 - s) := by
  obtain ⟨o, ho⟩ := abelian_heights_eq_lem_3044 hd
  have h_le_hyp_1830 : 1 ≤ o := by
    have := matrix_linear_exists_lem_470.abelian_heights_prop_lem_304
    unfold AbelianHeightsReductionNs2 at this
    rw [ho] at this
    exact_mod_cast this
  have hn : n.orderTop = ((0 : ℤ) : WithTop ℤ) :=
    abelian_heights_eq_of_coeff_lem_2 combinatoricsGraphDef_88.abelian_heights_prop_lem_162 (by rw [combinatoricsGraphDef_88.coeff]; exact hc)
  have hq : ((n / d) ^ 2).orderTop = ((-(2 * o) : ℤ) : WithTop ℤ) := by
    rw [sq, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hn,
      abelian_heights_eq_lem_2494 ho, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  have hcoeff : ((n / d) ^ 2 - s).coeff (-(2 * o)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, matrixLinearDef_666.abelian_heights_prop_lem_162.witt_subspace_eq_zero_lem_10 (by omega), sub_zero]
    exact HahnSeries.coeff_orderTop_ne hq
  exact abelian_heights_not_of_coeff_lem hcoeff (by omega)

end Reduction

section h_step_hyp_52000

lemma abelian_heights_eq_lem_3230 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x y : R) : V.toAffine.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Affine.negY, h1, h3]
  ring

lemma abelian_heights_eq_lem_224 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ ℓ : R) :
    V.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [Affine.addX, h1, h2]
  ring

lemma abelian_heights_eq_lem_504 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ y₁ ℓ : R) :
    V.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, h1, h2, h3]
  ring

lemma abelian_heights_eq_lem_1388 {F : Type} [Field F] [DecidableEq F] {V : WeierstrassCurve F}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    V.toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + V.a₄) / (2 * y₁) := by
  have hy' : y₁ ≠ V.toAffine.negY x₂ y₂ := by rwa [abelian_heights_eq_lem_3230 h]
  obtain ⟨h1, h2, h3⟩ := h
  rw [Affine.slope_of_Y_ne hx hy']
  simp only [Affine.negY, h1, h2, h3]
  congr 1 <;> ring

end h_step_hyp_52000

end Corollaries.AbelianHeightsReductionNs
