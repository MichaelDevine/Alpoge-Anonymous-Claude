module

public import Proofs.Weierstrass.WeierstrassPolyPowerSeries

@[expose] public section

namespace AuxNs3019.WeierstrassValuationNs

open PowerSeries WeierstrassCurve

section Reduction

variable {K : Type} [Field K]

def AuxNs3656 (a : LaurentSeries K) (c : K) : Prop :=
  ∃ F : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K F = a ∧ constantCoeff F = c

lemma laurent_lem_13 : AuxNs3656 (0 : LaurentSeries K) 0 :=
  ⟨0, map_zero _, map_zero _⟩

lemma laurent_lem_20 (n : ℕ) : AuxNs3656 (n : LaurentSeries K) (n : K) :=
  ⟨n, map_natCast _ n, map_natCast _ n⟩

lemma AuxNs3656.add {a b : LaurentSeries K} {c d : K} (ha : AuxNs3656 a c)
    (hb : AuxNs3656 b d) : AuxNs3656 (a + b) (c + d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F + G, map_add _ _ _, map_add _ _ _⟩

lemma AuxNs3656.aux_sym_191 {a : LaurentSeries K} {c : K} (ha : AuxNs3656 a c) :
    AuxNs3656 (-a) (-c) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨-F, map_neg _ _, map_neg _ _⟩

lemma AuxNs3656.aux_sym_60 {a b : LaurentSeries K} {c d : K} (ha : AuxNs3656 a c)
    (hb : AuxNs3656 b d) : AuxNs3656 (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hb.aux_sym_191

lemma AuxNs3656.mul {a b : LaurentSeries K} {c d : K} (ha : AuxNs3656 a c)
    (hb : AuxNs3656 b d) : AuxNs3656 (a * b) (c * d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F * G, map_mul _ _ _, map_mul _ _ _⟩

lemma AuxNs3656.pow {a : LaurentSeries K} {c : K} (ha : AuxNs3656 a c) (n : ℕ) :
    AuxNs3656 (a ^ n) (c ^ n) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨F ^ n, map_pow _ _ _, map_pow _ _ _⟩

lemma AuxNs3656.aux_decl_448 {a b : LaurentSeries K} {c d : K} (ha : AuxNs3656 a c)
    (hb : AuxNs3656 b d) (hd : d ≠ 0) : AuxNs3656 (a / b) (c / d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  refine ⟨F * G⁻¹, ?_, by rw [map_mul, constantCoeff_inv, div_eq_mul_inv]⟩
  have h1 : HahnSeries.ofPowerSeries ℤ K G * HahnSeries.ofPowerSeries ℤ K G⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel G hd, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma AuxNs3656.aux_lem_392 {a : LaurentSeries K} {c d : K} (hc : AuxNs3656 a c)
    (hd : AuxNs3656 a d) : c = d := by
  obtain ⟨F, rfl, rfl⟩ := hc
  obtain ⟨G, hG, rfl⟩ := hd
  rw [HahnSeries.ofPowerSeries_injective hG]

lemma AuxNs3656.aux_sym_356 {a : LaurentSeries K} {c : K} (h : AuxNs3656 a c)
    (hc : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hc (laurent_lem_13.aux_lem_392 h).symm

def AuxNs3366 (n : ℤ) (a : LaurentSeries K) : Prop :=
  (n : WithTop ℤ) ≤ a.orderTop

lemma AuxNs3366.add {n : ℤ} {a b : LaurentSeries K} (ha : AuxNs3366 n a)
    (hb : AuxNs3366 n b) : AuxNs3366 n (a + b) :=
  (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

lemma AuxNs3366.aux_sym_191 {n : ℤ} {a : LaurentSeries K} (ha : AuxNs3366 n a) :
    AuxNs3366 n (-a) := by
  unfold AuxNs3366
  rwa [HahnSeries.orderTop_neg]

lemma AuxNs3366.aux_sym_60 {n : ℤ} {a b : LaurentSeries K} (ha : AuxNs3366 n a)
    (hb : AuxNs3366 n b) : AuxNs3366 n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.aux_sym_191

lemma AuxNs3366.mul {n m : ℤ} {a b : LaurentSeries K} (ha : AuxNs3366 n a)
    (hb : AuxNs3366 m b) : AuxNs3366 (n + m) (a * b) := by
  unfold AuxNs3366
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add ha hb

lemma AuxNs3366.mono {n m : ℤ} {a : LaurentSeries K} (ha : AuxNs3366 n a)
    (h : m ≤ n) : AuxNs3366 m a :=
  (WithTop.coe_le_coe.2 h).trans ha

lemma AuxNs3366.aux_eq_zero_lem_20 {n m : ℤ} {a : LaurentSeries K}
    (ha : AuxNs3366 n a) (h : m < n) : a.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le ha)

lemma of_laurent_coeff_lem_6 {n m : ℤ} {a : LaurentSeries K} (h : a.coeff m ≠ 0)
    (hm : m < n) : ¬ AuxNs3366 n a :=
  fun ha => h (ha.aux_eq_zero_lem_20 hm)

lemma eq_of_laurent_coeff_lem_8 {n : ℤ} {a : LaurentSeries K} (ha : AuxNs3366 n a)
    (h : a.coeff n ≠ 0) : a.orderTop = n :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h) ha

lemma eq_of_laurent_lem_25 {a : LaurentSeries K} (ha : a ≠ 0) :
    ∃ o : ℤ, a.orderTop = o :=
  ⟨a.order, (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm⟩

lemma eq_of_laurent_lem_22 {a : LaurentSeries K} {o : ℤ} (h : a.orderTop = o) :
    a⁻¹.orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨s, hs⟩ := eq_of_laurent_lem_25 (inv_ne_zero ha)
  have hm := HahnSeries.orderTop_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, HahnSeries.orderTop_one, h, hs, ← WithTop.coe_add] at hm
  have hs' : o + s = 0 := by exact_mod_cast hm.symm
  rw [hs, WithTop.coe_inj]
  omega

lemma AuxNs3656.of_laurent_lem_8 {a : LaurentSeries K} {c : K} (h : AuxNs3656 a c) :
    AuxNs3366 0 a := by
  obtain ⟨F, rfl, -⟩ := h
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  simp [PowerSeries.coeff_coe, WithTop.coe_lt_coe.1 hj]

lemma coeff_of_laurent_lem {a : LaurentSeries K} (h : AuxNs3366 0 a) :
    AuxNs3656 a (a.coeff 0) := by
  have aux_sym_6589 : Valued.v a ≤ WithZero.exp (-(0 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => h.aux_eq_zero_lem_20 hn
  rw [neg_zero, WithZero.exp_zero] at aux_sym_6589
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K a).1 aux_sym_6589
  refine ⟨F, hF, ?_⟩
  rw [← hF, PowerSeries.coeff_coe]
  simp

lemma AuxNs3656.coeff {a : LaurentSeries K} {c : K} (h : AuxNs3656 a c) :
    a.coeff 0 = c :=
  (coeff_of_laurent_lem h.of_laurent_lem_8).aux_lem_392 h

lemma of_laurent_lem_7 {a : LaurentSeries K}
    (h : AuxNs3366 1 a) : AuxNs3656 a 0 := by
  have h0 := coeff_of_laurent_lem (h.mono zero_le_one)
  rwa [h.aux_eq_zero_lem_20 zero_lt_one] at h0

lemma AuxNs3656.of_laurent_lem_14 {a : LaurentSeries K} (h : AuxNs3656 a 0) :
    AuxNs3366 1 a := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · exact h.of_laurent_lem_8.aux_eq_zero_lem_20 hj0
  · exact h.coeff

lemma of_laurent_lem_4 {n d s : LaurentSeries K} {c e : K}
    (aux_sym_1009 : AuxNs3656 n c) (hc : c ≠ 0) (aux_sym_3555 : AuxNs3656 d 0) (hd : d ≠ 0)
    (aux_sym_4713 : AuxNs3656 s e) : ¬ AuxNs3366 0 ((n / d) ^ 2 - s) := by
  obtain ⟨o, ho⟩ := eq_of_laurent_lem_25 hd
  have h_step_6791 : 1 ≤ o := by
    have := aux_sym_3555.of_laurent_lem_14
    unfold AuxNs3366 at this
    rw [ho] at this
    exact_mod_cast this
  have hn : n.orderTop = ((0 : ℤ) : WithTop ℤ) :=
    eq_of_laurent_coeff_lem_8 aux_sym_1009.of_laurent_lem_8 (by rw [aux_sym_1009.coeff]; exact hc)
  have hq : ((n / d) ^ 2).orderTop = ((-(2 * o) : ℤ) : WithTop ℤ) := by
    rw [sq, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hn,
      eq_of_laurent_lem_22 ho, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  have hcoeff : ((n / d) ^ 2 - s).coeff (-(2 * o)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, aux_sym_4713.of_laurent_lem_8.aux_eq_zero_lem_20 (by omega), sub_zero]
    exact HahnSeries.coeff_orderTop_ne hq
  exact of_laurent_coeff_lem_6 hcoeff (by omega)

end Reduction

section h_step_46046

lemma eq_of_weierstrass_lem_100 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x y : R) : V.toAffine.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Affine.negY, h1, h3]
  ring

lemma eq_of_weierstrass_lem_8 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ ℓ : R) :
    V.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [Affine.addX, h1, h2]
  ring

lemma eq_of_weierstrass_lem_13 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ y₁ ℓ : R) :
    V.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, h1, h2, h3]
  ring

lemma eq_of_weierstrass_lem_45 {F : Type} [Field F] [DecidableEq F] {V : WeierstrassCurve F}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    V.toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + V.a₄) / (2 * y₁) := by
  have hy' : y₁ ≠ V.toAffine.negY x₂ y₂ := by rwa [eq_of_weierstrass_lem_100 h]
  obtain ⟨h1, h2, h3⟩ := h
  rw [Affine.slope_of_Y_ne hx hy']
  simp only [Affine.negY, h1, h2, h3]
  congr 1 <;> ring

end h_step_46046

end AuxNs3019.WeierstrassValuationNs
