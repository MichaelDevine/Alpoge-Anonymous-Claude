module
public import Proofs.Weierstrass.WeierstrassPrime4

@[expose] public section

namespace AuxNs3019

open AuxNs531 WeierstrassCurve

section h_step_26290

variable {R : Type*} [CommRing R] {q x y c : R} {i j k l m : ℕ}

private lemma aux_lem_18551 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma aux_sym_5975 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma aux_lem_2068 (hk : m < k) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ (m + 1) ∣ y) : ¬ q ^ k ∣ x + y :=
  fun h ↦ (aux_sym_5975 hx hy).2 ((pow_dvd_pow q hk).trans h)

private lemma aux_iff_lem_1067 (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma aux_iff_lem_879 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable (W : WeierstrassCurve R)

private lemma aux_lem_30631 (h₁ : q ^ i ∣ W.a₁) (h₂ : q ^ j ∣ W.a₂) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₂ := by
  rw [b₂, sq]
  exact dvd_add (aux_lem_18551 hi h₁ h₁) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₂) 4)

private lemma aux_lem_21942 (h₁ : q ^ i ∣ W.a₁) (h₃ : q ^ j ∣ W.a₃) (h₄ : q ^ l ∣ W.a₄)
    (hij : k ≤ i + j) (hl : k ≤ l) : q ^ k ∣ W.b₄ :=
  dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow q hl).trans h₄) 2) (aux_lem_18551 hij h₁ h₃)

private lemma aux_lem_22639 (h₃ : q ^ i ∣ W.a₃) (h₆ : q ^ j ∣ W.a₆) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₆ := by
  rw [b₆, sq]
  exact dvd_add (aux_lem_18551 hi h₃ h₃) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₆) 4)

private lemma aux_lem_20134 (hu : IsUnit (4 : R)) (h₂ : q ^ i ∣ W.b₂) (h₆ : q ^ j ∣ W.b₆)
    (h₄ : q ^ l ∣ W.b₄) (hij : k ≤ i + j) (hl : k ≤ l + l) : q ^ k ∣ W.b₈ := by
  rw [← hu.dvd_mul_left, b_relation, sq]
  exact dvd_sub (aux_lem_18551 hij h₂ h₆) (aux_lem_18551 hl h₄ h₄)

private lemma aux_lem_22151 (hu : IsUnit (4 : R))
    (h : q ^ k ∣ W.b₂ * W.b₆ - W.b₄ ^ 2 ∧ ¬ q ^ (k + 1) ∣ W.b₂ * W.b₆ - W.b₄ ^ 2) :
    q ^ k ∣ W.b₈ ∧ ¬ q ^ (k + 1) ∣ W.b₈ := by
  rwa [← b_relation, aux_iff_lem_1067 hu] at h

variable [IsDomain R]

private lemma iff_of_prime_lem_9 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma of_prime_lem_17 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, aux_sym_6589⟩ := hy
  rw [iff_of_prime_lem_9 hq] at hu aux_sym_6589
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    iff_of_prime_lem_9 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu aux_sym_6589⟩

private lemma of_prime_lem_77 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) :
    q ^ (m + (m + m)) ∣ x * (x * x) ∧ ¬ q ^ (m + (m + m) + 1) ∣ x * (x * x) :=
  of_prime_lem_17 hq hx (of_prime_lem_17 hq hx hx)

end h_step_26290

private lemma prime_lem : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p

private lemma aux_sym_2710 : IsUnit (2 : ℤ_[3]) := by
  have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by norm_num
  have hu := PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one ((2 : ℤ) : ℤ_[3]))
    (not_lt.1 fun h' ↦ h ((PadicInt.norm_int_lt_one_iff_dvd 2).1 h'))
  simpa using hu

private lemma aux_lem_31411 : IsUnit (4 : ℤ_[3]) := by
  simpa [show (4 : ℤ_[3]) = 2 ^ 2 by norm_num] using aux_sym_2710.pow 2

private lemma aux_lem_10680 : IsUnit (8 : ℤ_[3]) := by
  simpa [show (8 : ℤ_[3]) = 2 ^ 3 by norm_num] using aux_sym_2710.pow 3

private lemma aux_lem_12382 : ((3 : ℕ) : ℤ_[3]) ^ 2 ∣ 9 := ⟨1, by norm_num⟩

private lemma aux_lem_2796 :
    ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ 27 ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ 27 := by
  rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 * 1 by norm_num,
    iff_of_prime_lem_9 prime_lem]
  exact ⟨dvd_mul_right _ _, prime_lem.not_dvd_one⟩

private lemma aux_lem_8281 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m)) ∣ -(27 * (x * x)) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m) + 1) ∣ -(27 * (x * x)) :=
  aux_iff_lem_879.2 <|
    of_prime_lem_17 prime_lem aux_lem_2796 (of_prime_lem_17 prime_lem hx hx)

private lemma aux_lem_7277 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m)) ∣ -(8 * (x * (x * x))) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m) + 1) ∣ -(8 * (x * (x * x))) :=
  aux_iff_lem_879.2 <|
    (aux_iff_lem_1067 aux_lem_10680).2 (of_prime_lem_77 prime_lem hx)

private lemma aux_lem_28914 {x y : ℤ_[3]} {m n : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ n ∣ y ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (n + 1) ∣ y) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + m + n) ∣ -(x * x * y) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + m + n + 1) ∣ -(x * x * y) :=
  aux_iff_lem_879.2 <|
    of_prime_lem_17 prime_lem (of_prime_lem_17 prime_lem hx hx) hy

private lemma aux_lem_8362 {x y z : ℤ_[3]} {i j l k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hz : ((3 : ℕ) : ℤ_[3]) ^ l ∣ z) (hk : k ≤ 2 + (i + j + l)) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ 9 * (x * y * z) :=
  aux_lem_18551 hk aux_lem_12382
    (aux_lem_18551 le_rfl (aux_lem_18551 le_rfl hx hy) hz)

private lemma aux_lem_21169 {x y : ℤ_[3]} {i j k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hk : k ≤ i + i + j) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(x * x * y) :=
  dvd_neg.2 (aux_lem_18551 hk (aux_lem_18551 le_rfl hx hx) hy)

private lemma aux_lem_24917 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ i + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(8 * (x * (x * x))) :=
  dvd_neg.2 (dvd_mul_of_dvd_right (aux_lem_18551 hk hx (aux_lem_18551 le_rfl hx hx)) 8)

private lemma aux_lem_14366 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ 3 + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(27 * (x * x)) :=
  dvd_neg.2 (aux_lem_18551 hk aux_lem_2796.1 (aux_lem_18551 le_rfl hx hx))

section Discriminant

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma aux_eq_lem_16345 : W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
    (-(8 * (W.b₄ * (W.b₄ * W.b₄))) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma aux_eq_lem_12533 : W.Δ = -(8 * (W.b₄ * (W.b₄ * W.b₄))) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma aux_eq_lem_3012 : W.Δ = -(27 * (W.b₆ * W.b₆)) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(8 * (W.b₄ * (W.b₄ * W.b₄))) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

end Discriminant

private lemma aux_lem_30622 : weierstrassPrimeDef_38 3 .ctor 12 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_step_8865⟩
  have hb₂ := aux_lem_30631 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_step_11590 := aux_lem_21942 W (k := 3) h₁ h₃ h₄ (by norm_num) le_rfl
  have h_step_44475 : ((3 : ℕ) : ℤ_[3]) ^ 4 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₆ :=
    ⟨aux_lem_22639 W h₃ h₆ (by norm_num) le_rfl, h_step_8865⟩
  by_cases h_step_31931 : ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄
  · by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
    · have h_step_54017 := aux_lem_20134 W (k := 7) aux_lem_31411 h₂' h_step_44475.1 h_step_31931 (by norm_num) (by norm_num)
      rw [aux_eq_lem_3012]
      refine aux_lem_2068 (by norm_num) (aux_lem_8281 h_step_44475)
        (dvd_add (dvd_add (aux_lem_21169 h₂' h_step_54017 ?_) (aux_lem_24917 h_step_31931 ?_))
          (aux_lem_8362 h₂' h_step_31931 h_step_44475.1 ?_)) <;> norm_num
    · have h_step_54017 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 4) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 4 + 1) ∣ W.b₈ := by
        refine aux_lem_22151 W aux_lem_31411 ?_
        rw [sub_eq_add_neg, sq]
        exact aux_sym_5975 (of_prime_lem_17 prime_lem ⟨hb₂, h₂'⟩ h_step_44475)
          (dvd_neg.2 (aux_lem_18551 (by norm_num) h_step_31931 h_step_31931))
      rw [aux_eq_lem_16345]
      refine aux_lem_2068 (by norm_num) (aux_lem_28914 ⟨hb₂, h₂'⟩ h_step_54017)
        (dvd_add (dvd_add (aux_lem_24917 h_step_31931 ?_) (aux_lem_14366 h_step_44475.1 ?_))
          (aux_lem_8362 hb₂ h_step_31931 h_step_44475.1 ?_)) <;> norm_num
  · have h_step_54017 := aux_lem_20134 W (k := 6) aux_lem_31411 hb₂ h_step_44475.1 h_step_11590 (by norm_num) (by norm_num)
    rw [aux_eq_lem_12533]
    refine aux_lem_2068 (by norm_num) (aux_lem_7277 ⟨h_step_11590, h_step_31931⟩)
      (dvd_add (dvd_add (aux_lem_21169 hb₂ h_step_54017 ?_) (aux_lem_14366 h_step_44475.1 ?_))
        (aux_lem_8362 hb₂ h_step_11590 h_step_44475.1 ?_)) <;> norm_num

private lemma aux_lem_4981 : weierstrassPrimeDef_38 3 .ctor_2 13 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_step_31931⟩
  have hb₂ := aux_lem_30631 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_step_11590 : ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ W.b₄ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄ := by
    rw [b₄]
    exact aux_sym_5975 ((aux_iff_lem_1067 aux_sym_2710).2 ⟨h₄, h_step_31931⟩)
      (aux_lem_18551 (by norm_num) h₁ h₃)
  have h_step_44475 := aux_lem_22639 W (k := 5) h₃ h₆ (by norm_num) le_rfl
  have h_step_54017 := aux_lem_20134 W (k := 6) aux_lem_31411 hb₂ h_step_44475 h_step_11590.1 (by norm_num) (by norm_num)
  rw [aux_eq_lem_12533]
  refine aux_lem_2068 (by norm_num) (aux_lem_7277 h_step_11590)
    (dvd_add (dvd_add (aux_lem_21169 hb₂ h_step_54017 ?_) (aux_lem_14366 h_step_44475 ?_))
      (aux_lem_8362 hb₂ h_step_11590.1 h_step_44475 ?_)) <;> norm_num

private lemma aux_lem_3441 : weierstrassPrimeDef_38 3 .ctor_10 14 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_step_8865⟩
  have hb₂ := aux_lem_30631 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_step_11590 := aux_lem_21942 W (k := 4) h₁ h₃ h₄ (by norm_num) le_rfl
  have h_step_44475 : ((3 : ℕ) : ℤ_[3]) ^ 5 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (5 + 1) ∣ W.b₆ := by
    rw [b₆, add_comm, sq]
    exact aux_sym_5975 ((aux_iff_lem_1067 aux_lem_31411).2 ⟨h₆, h_step_8865⟩)
      (aux_lem_18551 (by norm_num) h₃ h₃)
  by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
  · have h_step_54017 := aux_lem_20134 W (k := 8) aux_lem_31411 h₂' h_step_44475.1 h_step_11590 (by norm_num) (by norm_num)
    by_cases h_step_31931 : ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₄
    · rw [aux_eq_lem_3012]
      refine aux_lem_2068 (by norm_num) (aux_lem_8281 h_step_44475)
        (dvd_add (dvd_add (aux_lem_21169 h₂' h_step_54017 ?_) (aux_lem_24917 h_step_31931 ?_))
          (aux_lem_8362 h₂' h_step_31931 h_step_44475.1 ?_)) <;> norm_num
    · rw [aux_eq_lem_12533]
      refine aux_lem_2068 (by norm_num) (aux_lem_7277 ⟨h_step_11590, h_step_31931⟩)
        (dvd_add (dvd_add (aux_lem_21169 h₂' h_step_54017 ?_) (aux_lem_14366 h_step_44475.1 ?_))
          (aux_lem_8362 h₂' h_step_11590 h_step_44475.1 ?_)) <;> norm_num
  · have h_step_54017 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 5) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 5 + 1) ∣ W.b₈ := by
      refine aux_lem_22151 W aux_lem_31411 ?_
      rw [sub_eq_add_neg, sq]
      exact aux_sym_5975 (of_prime_lem_17 prime_lem ⟨hb₂, h₂'⟩ h_step_44475)
        (dvd_neg.2 (aux_lem_18551 (by norm_num) h_step_11590 h_step_11590))
    rw [aux_eq_lem_16345]
    refine aux_lem_2068 (by norm_num) (aux_lem_28914 ⟨hb₂, h₂'⟩ h_step_54017)
      (dvd_add (dvd_add (aux_lem_24917 h_step_11590 ?_) (aux_lem_14366 h_step_44475.1 ?_))
        (aux_lem_8362 hb₂ h_step_11590 h_step_44475.1 ?_)) <;> norm_num

theorem aux_lem_9031 : auxDef_7530 :=
  ⟨aux_lem_30622, aux_lem_4981, aux_lem_3441⟩

end AuxNs3019
