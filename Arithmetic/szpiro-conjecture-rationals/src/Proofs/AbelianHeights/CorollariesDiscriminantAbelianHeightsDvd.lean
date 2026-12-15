module
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5

@[expose] public section

namespace Corollaries

open ConductorCount WeierstrassCurve

section h_step_hyp_29752

variable {R : Type*} [CommRing R] {q x y c : R} {i j k l m : ℕ}

private lemma abelian_heights_dvd_lem_114 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma abelian_heights_dvd_lem_108 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma abelian_heights_dvd_lem_10 (hk : m < k) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ (m + 1) ∣ y) : ¬ q ^ k ∣ x + y :=
  fun h ↦ (abelian_heights_dvd_lem_108 hx hy).2 ((pow_dvd_pow q hk).trans h)

private lemma abelian_heights_iff_lem_88 (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma abelian_heights_iff_lem_74 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable (W : WeierstrassCurve R)

private lemma abelian_heights_dvd_lem_208 (h₁ : q ^ i ∣ W.a₁) (h₂ : q ^ j ∣ W.a₂) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₂ := by
  rw [b₂, sq]
  exact dvd_add (abelian_heights_dvd_lem_114 hi h₁ h₁) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₂) 4)

private lemma abelian_heights_dvd_lem_136 (h₁ : q ^ i ∣ W.a₁) (h₃ : q ^ j ∣ W.a₃) (h₄ : q ^ l ∣ W.a₄)
    (hij : k ≤ i + j) (hl : k ≤ l) : q ^ k ∣ W.b₄ :=
  dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow q hl).trans h₄) 2) (abelian_heights_dvd_lem_114 hij h₁ h₃)

private lemma abelian_heights_dvd_lem_144 (h₃ : q ^ i ∣ W.a₃) (h₆ : q ^ j ∣ W.a₆) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₆ := by
  rw [b₆, sq]
  exact dvd_add (abelian_heights_dvd_lem_114 hi h₃ h₃) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₆) 4)

private lemma abelian_heights_dvd_lem_128 (hu : IsUnit (4 : R)) (h₂ : q ^ i ∣ W.b₂) (h₆ : q ^ j ∣ W.b₆)
    (h₄ : q ^ l ∣ W.b₄) (hij : k ≤ i + j) (hl : k ≤ l + l) : q ^ k ∣ W.b₈ := by
  rw [← hu.dvd_mul_left, b_relation, sq]
  exact dvd_sub (abelian_heights_dvd_lem_114 hij h₂ h₆) (abelian_heights_dvd_lem_114 hl h₄ h₄)

private lemma abelian_heights_dvd_lem_140 (hu : IsUnit (4 : R))
    (h : q ^ k ∣ W.b₂ * W.b₆ - W.b₄ ^ 2 ∧ ¬ q ^ (k + 1) ∣ W.b₂ * W.b₆ - W.b₄ ^ 2) :
    q ^ k ∣ W.b₈ ∧ ¬ q ^ (k + 1) ∣ W.b₈ := by
  rwa [← b_relation, abelian_heights_iff_lem_88 hu] at h

variable [IsDomain R]

private lemma prime_iff_lem_14 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma abelian_heights_dvd_of_prime_lem_2 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, core_arithmetic_eq_lem_15176⟩ := hy
  rw [prime_iff_lem_14 hq] at hu core_arithmetic_eq_lem_15176
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    prime_iff_lem_14 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu core_arithmetic_eq_lem_15176⟩

private lemma abelian_heights_dvd_of_prime_lem_20 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) :
    q ^ (m + (m + m)) ∣ x * (x * x) ∧ ¬ q ^ (m + (m + m) + 1) ∣ x * (x * x) :=
  abelian_heights_dvd_of_prime_lem_2 hq hx (abelian_heights_dvd_of_prime_lem_2 hq hx hx)

end h_step_hyp_29752

private lemma prime_eq_lem : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p

private lemma core_arithmetic_prop_of_prime_lem_32 : IsUnit (2 : ℤ_[3]) := by
  have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by norm_num
  have hu := PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one ((2 : ℤ) : ℤ_[3]))
    (not_lt.1 fun h' ↦ h ((PadicInt.norm_int_lt_one_iff_dvd 2).1 h'))
  simpa using hu

private lemma abelian_heights_eq_lem_3056 : IsUnit (4 : ℤ_[3]) := by
  simpa [show (4 : ℤ_[3]) = 2 ^ 2 by norm_num] using core_arithmetic_prop_of_prime_lem_32.pow 2

private lemma abelian_heights_dvd_lem_50 : IsUnit (8 : ℤ_[3]) := by
  simpa [show (8 : ℤ_[3]) = 2 ^ 3 by norm_num] using core_arithmetic_prop_of_prime_lem_32.pow 3

private lemma abelian_heights_dvd_lem_62 : ((3 : ℕ) : ℤ_[3]) ^ 2 ∣ 9 := ⟨1, by norm_num⟩

private lemma abelian_heights_dvd_lem_12 :
    ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ 27 ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ 27 := by
  rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 * 1 by norm_num,
    prime_iff_lem_14 prime_eq_lem]
  exact ⟨dvd_mul_right _ _, prime_eq_lem.not_dvd_one⟩

private lemma abelian_heights_dvd_lem_32 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m)) ∣ -(27 * (x * x)) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m) + 1) ∣ -(27 * (x * x)) :=
  abelian_heights_iff_lem_74.2 <|
    abelian_heights_dvd_of_prime_lem_2 prime_eq_lem abelian_heights_dvd_lem_12 (abelian_heights_dvd_of_prime_lem_2 prime_eq_lem hx hx)

private lemma abelian_heights_dvd_lem_26 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m)) ∣ -(8 * (x * (x * x))) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m) + 1) ∣ -(8 * (x * (x * x))) :=
  abelian_heights_iff_lem_74.2 <|
    (abelian_heights_iff_lem_88 abelian_heights_dvd_lem_50).2 (abelian_heights_dvd_of_prime_lem_20 prime_eq_lem hx)

private lemma abelian_heights_dvd_lem_192 {x y : ℤ_[3]} {m n : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ n ∣ y ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (n + 1) ∣ y) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + m + n) ∣ -(x * x * y) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + m + n + 1) ∣ -(x * x * y) :=
  abelian_heights_iff_lem_74.2 <|
    abelian_heights_dvd_of_prime_lem_2 prime_eq_lem (abelian_heights_dvd_of_prime_lem_2 prime_eq_lem hx hx) hy

private lemma abelian_heights_dvd_lem_34 {x y z : ℤ_[3]} {i j l k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hz : ((3 : ℕ) : ℤ_[3]) ^ l ∣ z) (hk : k ≤ 2 + (i + j + l)) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ 9 * (x * y * z) :=
  abelian_heights_dvd_lem_114 hk abelian_heights_dvd_lem_62
    (abelian_heights_dvd_lem_114 le_rfl (abelian_heights_dvd_lem_114 le_rfl hx hy) hz)

private lemma abelian_heights_dvd_lem_134 {x y : ℤ_[3]} {i j k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hk : k ≤ i + i + j) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(x * x * y) :=
  dvd_neg.2 (abelian_heights_dvd_lem_114 hk (abelian_heights_dvd_lem_114 le_rfl hx hx) hy)

private lemma abelian_heights_dvd_lem_162 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ i + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(8 * (x * (x * x))) :=
  dvd_neg.2 (dvd_mul_of_dvd_right (abelian_heights_dvd_lem_114 hk hx (abelian_heights_dvd_lem_114 le_rfl hx hx)) 8)

private lemma abelian_heights_dvd_lem_84 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ 3 + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(27 * (x * x)) :=
  dvd_neg.2 (abelian_heights_dvd_lem_114 hk abelian_heights_dvd_lem_12.1 (abelian_heights_dvd_lem_114 le_rfl hx hx))

section Discriminant

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma abelian_heights_eq_lem_3194 : W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
    (-(8 * (W.b₄ * (W.b₄ * W.b₄))) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma abelian_heights_eq_lem_2434 : W.Δ = -(8 * (W.b₄ * (W.b₄ * W.b₄))) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma abelian_heights_eq_lem_546 : W.Δ = -(27 * (W.b₆ * W.b₆)) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(8 * (W.b₄ * (W.b₄ * W.b₄))) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

end Discriminant

private lemma abelian_heights_eq_lem_2986 : IsPrimeDvdPred20 3 .val_fld_1134 12 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_log_le_hyp_170⟩
  have hb₂ := abelian_heights_dvd_lem_208 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_ne_zero_hyp_388 := abelian_heights_dvd_lem_136 W (k := 3) h₁ h₃ h₄ (by norm_num) le_rfl
  have h_eq_hyp_7738 : ((3 : ℕ) : ℤ_[3]) ^ 4 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₆ :=
    ⟨abelian_heights_dvd_lem_144 W h₃ h₆ (by norm_num) le_rfl, h_log_le_hyp_170⟩
  by_cases h_step_hyp_36200 : ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄
  · by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
    · have h_eq_hyp_9462 := abelian_heights_dvd_lem_128 W (k := 7) abelian_heights_eq_lem_3056 h₂' h_eq_hyp_7738.1 h_step_hyp_36200 (by norm_num) (by norm_num)
      rw [abelian_heights_eq_lem_546]
      refine abelian_heights_dvd_lem_10 (by norm_num) (abelian_heights_dvd_lem_32 h_eq_hyp_7738)
        (dvd_add (dvd_add (abelian_heights_dvd_lem_134 h₂' h_eq_hyp_9462 ?_) (abelian_heights_dvd_lem_162 h_step_hyp_36200 ?_))
          (abelian_heights_dvd_lem_34 h₂' h_step_hyp_36200 h_eq_hyp_7738.1 ?_)) <;> norm_num
    · have h_eq_hyp_9462 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 4) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 4 + 1) ∣ W.b₈ := by
        refine abelian_heights_dvd_lem_140 W abelian_heights_eq_lem_3056 ?_
        rw [sub_eq_add_neg, sq]
        exact abelian_heights_dvd_lem_108 (abelian_heights_dvd_of_prime_lem_2 prime_eq_lem ⟨hb₂, h₂'⟩ h_eq_hyp_7738)
          (dvd_neg.2 (abelian_heights_dvd_lem_114 (by norm_num) h_step_hyp_36200 h_step_hyp_36200))
      rw [abelian_heights_eq_lem_3194]
      refine abelian_heights_dvd_lem_10 (by norm_num) (abelian_heights_dvd_lem_192 ⟨hb₂, h₂'⟩ h_eq_hyp_9462)
        (dvd_add (dvd_add (abelian_heights_dvd_lem_162 h_step_hyp_36200 ?_) (abelian_heights_dvd_lem_84 h_eq_hyp_7738.1 ?_))
          (abelian_heights_dvd_lem_34 hb₂ h_step_hyp_36200 h_eq_hyp_7738.1 ?_)) <;> norm_num
  · have h_eq_hyp_9462 := abelian_heights_dvd_lem_128 W (k := 6) abelian_heights_eq_lem_3056 hb₂ h_eq_hyp_7738.1 h_ne_zero_hyp_388 (by norm_num) (by norm_num)
    rw [abelian_heights_eq_lem_2434]
    refine abelian_heights_dvd_lem_10 (by norm_num) (abelian_heights_dvd_lem_26 ⟨h_ne_zero_hyp_388, h_step_hyp_36200⟩)
      (dvd_add (dvd_add (abelian_heights_dvd_lem_134 hb₂ h_eq_hyp_9462 ?_) (abelian_heights_dvd_lem_84 h_eq_hyp_7738.1 ?_))
        (abelian_heights_dvd_lem_34 hb₂ h_ne_zero_hyp_388 h_eq_hyp_7738.1 ?_)) <;> norm_num

private lemma abelian_heights_eq_lem_464 : IsPrimeDvdPred20 3 .val_fld_1782 13 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_step_hyp_36200⟩
  have hb₂ := abelian_heights_dvd_lem_208 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_ne_zero_hyp_388 : ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ W.b₄ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄ := by
    rw [b₄]
    exact abelian_heights_dvd_lem_108 ((abelian_heights_iff_lem_88 core_arithmetic_prop_of_prime_lem_32).2 ⟨h₄, h_step_hyp_36200⟩)
      (abelian_heights_dvd_lem_114 (by norm_num) h₁ h₃)
  have h_eq_hyp_7738 := abelian_heights_dvd_lem_144 W (k := 5) h₃ h₆ (by norm_num) le_rfl
  have h_eq_hyp_9462 := abelian_heights_dvd_lem_128 W (k := 6) abelian_heights_eq_lem_3056 hb₂ h_eq_hyp_7738 h_ne_zero_hyp_388.1 (by norm_num) (by norm_num)
  rw [abelian_heights_eq_lem_2434]
  refine abelian_heights_dvd_lem_10 (by norm_num) (abelian_heights_dvd_lem_26 h_ne_zero_hyp_388)
    (dvd_add (dvd_add (abelian_heights_dvd_lem_134 hb₂ h_eq_hyp_9462 ?_) (abelian_heights_dvd_lem_84 h_eq_hyp_7738 ?_))
      (abelian_heights_dvd_lem_34 hb₂ h_ne_zero_hyp_388.1 h_eq_hyp_7738 ?_)) <;> norm_num

private lemma abelian_heights_eq_lem_296 : IsPrimeDvdPred20 3 .val_fld_6626 14 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_log_le_hyp_170⟩
  have hb₂ := abelian_heights_dvd_lem_208 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_ne_zero_hyp_388 := abelian_heights_dvd_lem_136 W (k := 4) h₁ h₃ h₄ (by norm_num) le_rfl
  have h_eq_hyp_7738 : ((3 : ℕ) : ℤ_[3]) ^ 5 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (5 + 1) ∣ W.b₆ := by
    rw [b₆, add_comm, sq]
    exact abelian_heights_dvd_lem_108 ((abelian_heights_iff_lem_88 abelian_heights_eq_lem_3056).2 ⟨h₆, h_log_le_hyp_170⟩)
      (abelian_heights_dvd_lem_114 (by norm_num) h₃ h₃)
  by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
  · have h_eq_hyp_9462 := abelian_heights_dvd_lem_128 W (k := 8) abelian_heights_eq_lem_3056 h₂' h_eq_hyp_7738.1 h_ne_zero_hyp_388 (by norm_num) (by norm_num)
    by_cases h_step_hyp_36200 : ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₄
    · rw [abelian_heights_eq_lem_546]
      refine abelian_heights_dvd_lem_10 (by norm_num) (abelian_heights_dvd_lem_32 h_eq_hyp_7738)
        (dvd_add (dvd_add (abelian_heights_dvd_lem_134 h₂' h_eq_hyp_9462 ?_) (abelian_heights_dvd_lem_162 h_step_hyp_36200 ?_))
          (abelian_heights_dvd_lem_34 h₂' h_step_hyp_36200 h_eq_hyp_7738.1 ?_)) <;> norm_num
    · rw [abelian_heights_eq_lem_2434]
      refine abelian_heights_dvd_lem_10 (by norm_num) (abelian_heights_dvd_lem_26 ⟨h_ne_zero_hyp_388, h_step_hyp_36200⟩)
        (dvd_add (dvd_add (abelian_heights_dvd_lem_134 h₂' h_eq_hyp_9462 ?_) (abelian_heights_dvd_lem_84 h_eq_hyp_7738.1 ?_))
          (abelian_heights_dvd_lem_34 h₂' h_ne_zero_hyp_388 h_eq_hyp_7738.1 ?_)) <;> norm_num
  · have h_eq_hyp_9462 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 5) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 5 + 1) ∣ W.b₈ := by
      refine abelian_heights_dvd_lem_140 W abelian_heights_eq_lem_3056 ?_
      rw [sub_eq_add_neg, sq]
      exact abelian_heights_dvd_lem_108 (abelian_heights_dvd_of_prime_lem_2 prime_eq_lem ⟨hb₂, h₂'⟩ h_eq_hyp_7738)
        (dvd_neg.2 (abelian_heights_dvd_lem_114 (by norm_num) h_ne_zero_hyp_388 h_ne_zero_hyp_388))
    rw [abelian_heights_eq_lem_3194]
    refine abelian_heights_dvd_lem_10 (by norm_num) (abelian_heights_dvd_lem_192 ⟨hb₂, h₂'⟩ h_eq_hyp_9462)
      (dvd_add (dvd_add (abelian_heights_dvd_lem_162 h_ne_zero_hyp_388 ?_) (abelian_heights_dvd_lem_84 h_eq_hyp_7738.1 ?_))
        (abelian_heights_dvd_lem_34 hb₂ h_ne_zero_hyp_388 h_eq_hyp_7738.1 ?_)) <;> norm_num

theorem abelian_heights_eq_lem_894 : IsWittSubspaceEqPred866 :=
  ⟨abelian_heights_eq_lem_2986, abelian_heights_eq_lem_464, abelian_heights_eq_lem_296⟩

end Corollaries
